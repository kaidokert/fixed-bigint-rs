//! Per-target specifications: triple, toolchain pin, and the mnemonic
//! tables used by the parser.

use krabi_caliper::host::ct_asm::WholeSurfaceTarget as TargetSpec;
use krabi_caliper::host::isa as mnemonics;

/// MSRV toolchain the stable targets cross-build with — the workspace
/// `rust-version`. avr pins `"nightly"` (needs `build-std`), so it opts out.
const MSRV: &str = "1.88";

/// All targets we know how to verify, in priority order.
pub const TARGETS: &[TargetSpec] = &[
    // Priority 1: Cortex-M3/M4
    TargetSpec {
        triple: "thumbv7em-none-eabi",
        priority: 1,
        toolchain: MSRV,
        forbidden: mnemonics::THUMB_FORBIDDEN,
        allowed_cmov: mnemonics::THUMB_ALLOWED,
        thumb_it_blocks: true,
        call_mnemonics: mnemonics::THUMB_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
    TargetSpec {
        triple: "thumbv7m-none-eabi",
        priority: 1,
        toolchain: MSRV,
        forbidden: mnemonics::THUMB_FORBIDDEN,
        allowed_cmov: mnemonics::THUMB_ALLOWED,
        thumb_it_blocks: true,
        call_mnemonics: mnemonics::THUMB_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
    // Priority 2: Cortex-M0
    TargetSpec {
        triple: "thumbv6m-none-eabi",
        priority: 2,
        toolchain: MSRV,
        forbidden: mnemonics::THUMB_FORBIDDEN,
        allowed_cmov: mnemonics::THUMB_ALLOWED,
        thumb_it_blocks: false, // armv6m has no IT; no allowlist needed
        call_mnemonics: mnemonics::THUMB_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: THUMBV6M_EXTRA_HELPERS,
        extra_cargo_args: &[],
    },
    // Priority 3: 32-bit RISC-V
    TargetSpec {
        triple: "riscv32imc-unknown-none-elf",
        priority: 3,
        toolchain: MSRV,
        forbidden: mnemonics::RISCV_FORBIDDEN,
        allowed_cmov: &[],
        thumb_it_blocks: false,
        call_mnemonics: mnemonics::RISCV_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
    TargetSpec {
        triple: "riscv32imac-unknown-none-elf",
        priority: 3,
        toolchain: MSRV,
        forbidden: mnemonics::RISCV_FORBIDDEN,
        allowed_cmov: &[],
        thumb_it_blocks: false,
        call_mnemonics: mnemonics::RISCV_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
    // Priority 4: 8-bit AVR (nightly-only, needs build-std + target-cpu).
    // Modern rustc uses the `avr-none` triple and requires an explicit
    // `-C target-cpu=<mcu>`. The CI workflow sets RUSTFLAGS accordingly
    // and passes -Z build-std=core via extra_cargo_args.
    TargetSpec {
        triple: "avr-none",
        priority: 4,
        // Pinned nightly; see #197. Keep in sync with ct-verify.yml's avr row.
        toolchain: "nightly-2026-08-05",
        forbidden: mnemonics::AVR_FORBIDDEN,
        allowed_cmov: &[],
        thumb_it_blocks: false,
        call_mnemonics: mnemonics::AVR_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: AVR_EXTRA_HELPERS,
        extra_cargo_args: &["-Z", "build-std=core"],
    },
    // Priority 5: aarch64
    TargetSpec {
        triple: "aarch64-unknown-linux-gnu",
        priority: 5,
        toolchain: MSRV,
        forbidden: mnemonics::AARCH64_FORBIDDEN,
        allowed_cmov: mnemonics::AARCH64_ALLOWED,
        thumb_it_blocks: false,
        call_mnemonics: mnemonics::AARCH64_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
    // Priority 6: x86_64
    TargetSpec {
        triple: "x86_64-unknown-linux-gnu",
        priority: 6,
        toolchain: MSRV,
        forbidden: mnemonics::X86_64_FORBIDDEN,
        allowed_cmov: mnemonics::X86_64_ALLOWED,
        thumb_it_blocks: false,
        call_mnemonics: mnemonics::X86_64_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
    // Host fallback: aarch64-apple-darwin. Same mnemonic tables as
    // aarch64-linux. The CI matrix doesn't run this; it's here so
    // `cargo run -p ct-driver` works on macOS dev boxes without --target.
    TargetSpec {
        triple: "aarch64-apple-darwin",
        priority: 99,
        toolchain: "stable",
        forbidden: mnemonics::AARCH64_FORBIDDEN,
        allowed_cmov: mnemonics::AARCH64_ALLOWED,
        thumb_it_blocks: false,
        call_mnemonics: mnemonics::AARCH64_CALL,
        allowed_helpers: HELPER_ALLOWLIST,
        extra_allowed_helpers: &[],
        extra_cargo_args: &[],
    },
];

// At opt-level z these backends test the public limb count at loop entry.
// The counted-loop matcher misses the forward exit on Thumb and RISC-V
// and the split counter on AVR. Keep scanning the helper at s, where
// materializing the final carry as a bool has introduced value branches.
pub fn for_opt_level(mut target: TargetSpec, opt: &str) -> TargetSpec {
    if opt == "z"
        && matches!(
            target.triple,
            "thumbv7em-none-eabi"
                | "thumbv7m-none-eabi"
                | "riscv32imc-unknown-none-elf"
                | "riscv32imac-unknown-none-elf"
                | "avr-none"
        )
    {
        static Z_LOOP_HELPERS: std::sync::LazyLock<Vec<&str>> = std::sync::LazyLock::new(|| {
            let mut helpers = HELPER_ALLOWLIST.to_vec();
            helpers.push(r"fixed_bigint\.\.fixeduint\.\.FixedUInt.*subtle\.\.ConstantTimeGreater\$GT\$5ct_gt");
            helpers
        });
        target.allowed_helpers = &Z_LOOP_HELPERS;
    }
    target
}

/// Per-helper allowlist shared across every backend.
///
/// Sharing is intentional: each entry's CT-safety reasoning is
/// **source-semantic** — the function body is a public-bounded loop
/// (`for i in 0..N` with compile-time `N`, `while k < usize::BITS`,
/// or a copy/zero of a compile-time-sized buffer) — not a property of
/// any particular backend's lowering. A public-bounded loop compiles
/// to a branchful `cmp/b.lt` on every architecture we target; the
/// classification holds because the bound itself is public, not
/// because aarch64 happens to lower it a certain way.
///
/// Empirical check on this PR: each target in the CI matrix
/// (thumbv6m/7m/7em, riscv32imc/imac, aarch64-linux, x86_64-linux,
/// avr-none) was run through the helper-scope walker. Targets pass
/// with zero residual helper violations once their target-specific
/// upstream concerns are partitioned into `extra_allowed_helpers`
/// (e.g., thumbv6m's missing CLZ pulls in `__clzsi2` etc.). Anything
/// truly backend-specific belongs there, not here.
///
/// Keep entries narrow — match on demangled-ish substrings of the
/// rust symbol mangling so a typo or rename surfaces as a hard scope
/// miss rather than a silent skip. Add an entry only after confirming
/// the helper's body is a public-bounded loop; document the reason
/// inline. The same property is exercised independently by the
/// ctgrind harness on its supported targets, which catches secret
/// dependence directly through taint.
const HELPER_ALLOWLIST: &[&str] = &[
    // Bit-shift helpers. const_shl_ct / shr_ct iterate usize::BITS times
    // with a per-iteration mask-AND-XOR select; const_shl_impl / shr_impl
    // are reached from them with a non-tainted `amount = 1 << k`.
    r"fixed_bigint9fixeduint12const_shl_ct",
    r"fixed_bigint9fixeduint12const_shr_ct",
    r"fixed_bigint9fixeduint14const_shl_impl",
    r"fixed_bigint9fixeduint14const_shr_impl",
    // Shift-amount normaliser. Reached from Nct paths only after PR #121
    // moved the Ct arm off it; the branches are on `bits >= bit_size`
    // (Nct caller's concern).
    r"fixed_bigint9fixeduint12bit_ops_impl22normalize_shift_amount",
    // Per-limb CT select. Branches are loop counter < N (compile-time).
    r"fixed_bigint9fixeduint15const_ct_select",
    // Per-limb scanners — leading/trailing zero counts, is_zero / is_one.
    // Loop bound is N (compile-time constant).
    r"fixed_bigint9fixeduint16const_is_zero_ct",
    r"fixed_bigint9fixeduint15const_is_one_ct",
    r"fixed_bigint9fixeduint11const_eq_ct",
    r"fixed_bigint9fixeduint22const_leading_zeros_ct",
    r"fixed_bigint9fixeduint23const_trailing_zeros_ct",
    // Per-limb arithmetic — N-bounded loops.
    r"fixed_bigint9fixeduint14add_with_carry",
    r"fixed_bigint9fixeduint15sub_with_borrow",
    // The 8/12/16-limb u32 form. Its only branch is the zero fill of the
    // N-word result before the written-out limbs overwrite it.
    r"fixed_bigint9fixeduint24sub_with_borrow_unrolled",
    r"fixed_bigint9fixeduint9const_mul",
    r"fixed_bigint9fixeduint8add_impl",
    r"fixed_bigint9fixeduint8sub_impl",
    // Widening carrying multiply: schoolbook full product + the CarryingMul
    // impl tail. Nested `i,j < N` loops over const N; `get_at`/`set_at` branch
    // on `pos = i+j < N` / `< 2N` (public counters), inlined here. The Ct
    // monomorph carries only the full-sweep carry tail (`while p < 2*N`) — the
    // Nct early-exit (`while carry && …`) folds away — so no secret-dependent
    // bound survives. Reached by the `carrying_mul` fixtures.
    r"fixed_bigint9fixeduint23extended_precision_impl14schoolbook_mul",
    r"fixed_bigint9fixeduint23extended_precision_impl126.*carrying_mul",
    // FixedUInt CIOS rows loop over public N. The Ct helpers take two
    // slices of length N. Their zip/min checks, entry guards and loop
    // exits depend only on those lengths and the index. The caller folds
    // the final carry (see the AVR u8 exception below). The cios fixtures
    // taint scalar, carry and accumulator under ctgrind.
    r"fixed_bigint9fixeduint17cios_row_ops_impl.*mul_acc",
    r"^_ZN12fixed_bigint9fixeduint17cios_row_ops_impl(?:10accumulate|5shift)17h[0-9a-f]{16}E$",
    // ct_checked_pow's square-and-multiply ladder iterates u32::BITS
    // times.
    r"fixed_bigint9fixeduint.*ct_checked_pow",
    // Trait impls on FixedUInt: bitwise ops, prim-int family, num_traits
    // identity, subtle's ConditionallySelectable / ConstantTime*. All
    // per-limb N-bounded loops.
    r"core\.\.ops\.\.bit\.\.(?:Not|BitOr|BitAnd|BitXor).*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    // const-num-traits trait impls on FixedUInt. The v0.4 migration
    // moved these to the external `const-num-traits` crate (path:
    // `const_num_traits::{int,identities,bounds,sign}::TraitName`).
    // The body shape is unchanged: all-N-bounded limb loops.
    r"const_num_traits\.\.int\.\.PrimBits.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    r"const_num_traits\.\.identities\.\.(?:Const)?(?:Zero|One).*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    r"const_num_traits\.\.bounds\.\.Bounded.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    r"const_num_traits\.\.sign\.\.Unsigned.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    // const-num-traits' Ct* trait wrappers (`ops::ct::Ct{IsZero,Parity,
    // IsPowerOfTwo,CheckedAdd,CheckedSub,CheckedMul}`) impl'd on
    // FixedUInt. The body is an N-bounded limb loop (AND-fold of
    // `ct_eq` against ZERO, or delegation to existing branchless
    // ops). Same shape as the predicate / arithmetic impls already
    // allowlisted.
    r"const_num_traits\.\.ops\.\.ct\.\.Ct(?:IsZero|Parity|IsPowerOfTwo|CheckedAdd|CheckedSub|CheckedMul)\b.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    // CtNonZero lives at `const_num_traits::typestate::CtNonZero`
    // (not in `ops::ct`); body is `ct_is_zero() + new_unchecked` so
    // covered by the CtIsZero allowance above, but spell it out so
    // a future move of the impl block isn't a silent regression.
    r"const_num_traits\.\.(?:ops\.\.typestate|typestate)\.\.CtNonZero.*fixed_bigint\.\.fixeduint",
    // Pre-migration mangled paths (kept for any vestigial codegen path
    // we haven't proven gone — comment out if a regex audit confirms
    // they're now dead).
    r"fixed_bigint\.\.const_numtraits\.\.ConstBitPrimInt.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    r"fixed_bigint\.\.const_numtraits\.\.ConstZero.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    r"fixed_bigint\.\.const_numtraits\.\.ConstBounded.*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    // FixedUInt's own from-byte-slice helpers (called from `From<[T; N]>`
    // through the byte-conversion path). Loop bound is `byte_index <
    // min(bytes.len(), N * WORD_SIZE)` — bytes.len() is the public
    // slice length, same shape as the per-limb helpers.
    r"fixed_bigint9fixeduint24impl_from_(?:le|be)_bytes_slice",
    // ARM EABI runtime helpers for 64-bit shifts (`__aeabi_ll{sl,sr}`).
    // Reached transitively from u64-backed `FixedUInt` shift/multiply
    // paths. Branchful on the shift amount, which we always pass as a
    // public counter (`1 << k` from a fixed iteration). Same shape as
    // the `__ashl{di,ti}3` family already allowlisted below.
    r"^_?__aeabi_l(?:lsl|lsr|asr)$",
    // Subtle impls use `<Self as Trait>` mangling (Self first, then
    // `as`, then trait) rather than the `<impl Trait for Self>`
    // mangling the bitwise / num_traits impls above use.
    r"fixed_bigint\.\.fixeduint\.\.FixedUInt.*subtle\.\.ConditionallySelectable",
    r"fixed_bigint\.\.fixeduint\.\.FixedUInt.*subtle\.\.ConstantTimeEq",
    // subtle's primitive u32 ct_gt: loop bound is u32::BITS = 32.
    r"\$LT\$u32\$u20\$as\$u20\$subtle\.\.ConstantTimeGreater\$GT\$5ct_gt",
    // subtle's slice `<[T] as ConstantTimeEq>::ct_eq`: iterates the
    // slice element-by-element, length is the slice length (public).
    // Same shape as our per-limb N-bounded loops.
    r"\$LT\$\$u5b\$T\$u5d\$.*subtle\.\.ConstantTimeEq.*5ct_eq",
    // Compiler-builtin and libc-class byte-copy / byte-zero helpers
    // reached transitively from array initialisation. All branchful
    // on size (public parameter), not on data — same shape as our own
    // per-limb loops.
    //
    // ARM EABI variants on thumb targets:
    r"^_?__aeabi_(?:memcpy|memset|memclr|memmove)\d*$",
    // Bare libc-style names (Linux/Mach-O) and their `__` variants
    // emitted by compiler-builtins:
    r"^_?_?(?:mem(?:cpy|set|clr|move|cmp)|bcmp)$",
    // The Rust `compiler_builtins::mem::{memcpy,memset,memmove,memcmp}`
    // implementations (mangled `_ZN17compiler_builtins3mem…E`). On
    // bare-metal targets without a libc, the bare-name symbols above
    // resolve to these. Branchful on length only.
    r"compiler_builtins3mem(?:6memcpy|6memset|7memmove|6memcmp)",
    // compiler-rt 128-bit shift helpers (`__ashlti3`, `__ashrti3`,
    // `__lshrti3`) and their 64-bit twins on 32-bit targets
    // (`__ashldi3`, etc.). Reached from any FixedUInt shift whose
    // backing limb pair spans a register width. The internal branches
    // are on the shift count, which our Ct shift helpers always pass
    // as a public-bounded `1 << k` from a public iteration counter.
    r"^__(?:ashl|ashr|lshr)[dt]i3$",
    // The shared full-width compare scan `const_cmp_ct`. MSB-to-LSB with
    // an `undecided` lock, no early return; loop bound is the operand
    // length (public). Backs FixedUInt's and HeaplessBigInt's Ct `Ord::cmp`.
    r"fixed_bigint9fixeduint12const_cmp_ct",
    // HeaplessBigInt's dedicated Ct shift barrels — the heapless twins of
    // FixedUInt's const_shl_ct / const_shr_ct / const_sh{l,r}_impl already
    // allowlisted above. `const_sh{l,r}_ct` loop `usize::BITS` public stages
    // with a per-limb black_box masked select on bit `k` of the secret amount;
    // each stage's `sh{l,r}_wp` shifts by the public `2^k`. Loop bounds are
    // `usize::BITS` and the operand `len` (public); the secret amount only
    // feeds `>> k & 1`. The `Ct` `<<`/`>>` operator arms route here (their
    // `match P::TAG` folds to just this call for the Ct monomorphisation).
    r"fixed_bigint8heapless5shift12const_shl_ct",
    r"fixed_bigint8heapless5shift12const_shr_ct",
    r"fixed_bigint8heapless5shift6shl_wp",
    r"fixed_bigint8heapless5shift6shr_wp",
    // ── HeaplessBigInt Ct helpers ──
    //
    // Heapless's width is a runtime `len` field, so its per-limb loops bound
    // on `len` / `max(len)` / `CAP` — all PUBLIC shape parameters — and
    // compile to a *register*-bounded `cmp; b.lt` rather than FixedUInt's
    // immediate-bounded form. The source-semantic property is identical: a
    // public-bounded loop. Each impl below was read and confirmed to branch
    // only on those bounds (the value flows through branchless per-limb
    // arithmetic / masked selects / xor-folds).
    //
    // Deliberately ABSENT: the `heapless::shift` `<<`/`>>` *operator* symbols.
    // They are dual-use — reachable with a secret amount — so an operator
    // symbol on its own is not attestable. The `Ct` arms instead route through
    // the dedicated barrels `const_shl_ct`/`const_shr_ct` (allowlisted below),
    // which take a public shift amount; the ops built on them
    // (is/next_power_of_two, midpoint) ARE fixtured through those barrels.

    // Whole heapless per-limb modules — bitwise (Not/BitAnd/Or/Xor), cmp
    // (PartialEq/Ord/subtle ConstantTime*/ConditionallySelectable/CtIsZero),
    // parity (CtParity), the two bit-scan modules (leading/trailing_zeros,
    // count_ones, swap_bytes, reverse_bits — the zero scans route through the
    // allowlisted const_*_ct helpers), and identities' Zero (is_zero) plus the
    // out-of-line `const_is_one_ct` fold behind One's is_one. `bits.rs` holds
    // the inherent `leading_zeros`; `cmp.rs` holds `Ord::cmp` (`limbs[..len]`
    // slice then `const_cmp_ct`).
    r"fixed_bigint\d*heapless(?:7bitwise|3cmp|6parity|9prim_bits|4bits)",
    r"fixed_bigint\d*heapless10identities.*(?:Const)?Zero",
    r"fixed_bigint\d*heapless10identities15const_is_one_ct",
    // heapless power_of_two: `IsPowerOfTwo`, the Ct `NextPowerOfTwo` and the
    // `ct_next_pow2` it shares. With the zero scan, `widened` and slice bounds
    // inlined (opt-level "s"), every forward branch reads the public `len`:
    // zero-length skip, `len <= CAP` bound, `widened` assert. The value path
    // is masked selects and `clz` (software CLZ on armv6m, which branches on
    // the value; that gap is recorded in THUMBV6M_EXTRA_HELPERS).
    r"fixed_bigint\d*heapless12power_of_two(?:.*(?:IsPowerOfTwo|NextPowerOfTwo)|12ct_next_pow2)",
    // heapless arith. Div/Rem here are Nct-only and never reached from a Ct
    // fixture; every helper a Ct op does reach — saturating (ct_select),
    // carrying/borrowing, wrapping/overflowing, the CtChecked* traits, and the
    // schoolbook multiply (`mul_slice`/CarryingMul, nested loops bounded on
    // public a_n/b_n/out_n) — is public-bounded.
    r"fixed_bigint\d*heapless5arith",
    // heapless CIOS row ops (`mul_acc_row`, `mul_acc_shift_row`): per-limb
    // loops bound on the public `multiplicand.len`, value through
    // `carrying_mul`/`carrying_add`. The shift row folds its final carry bool
    // to a word via `carrying_add(0, 0, bit)` — branchless, not `if bit`.
    r"fixed_bigint\d*heapless4cios.*mul_acc",
    // heapless construction (`from_limbs`/`all_limbs`/`limbs[..len]`) and the
    // core adapters it pulls in — `Zip`, array `IntoIter`, `RangeTo`
    // slice-index, array `Index`. All bounded by public array/slice lengths;
    // no fixture ever indexes by a secret. ctgrind independently taint-checks
    // secret-dependent access on its supported targets.
    r"fixed_bigint\d*heapless.*HeaplessBigInt.*(?:new_zero_with_len|7widened)",
    r"core\.\.iter\.\.adapters\.\.zip\.\.Zip",
    r"core4iter6traits8iterator8Iterator3zip",
    r"core\.\.ops\.\.index_range\.\.IndexRange.*Iterator\$GT\$4next",
    r"core\.\.array\.\.iter\.\.IntoIter",
    r"core\.\.ops\.\.range\.\.RangeTo.*slice\.\.index",
    r"core5array\d*_\$LT\$impl.*ops\.\.index\.\.Index",
    // subtle's primitive `<u{8,16,64} as ConstantTimeGreater>::ct_gt` reached
    // from heapless ConstantTimeGreater (the u32 form is already above).
    r"\$LT\$u(?:8|16|64)\$u20\$as\$u20\$subtle\.\.ConstantTimeGreater\$GT\$5ct_gt",
];

/// Thumbv6m-specific extras layered onto `HELPER_ALLOWLIST`.
///
/// Cortex-M0 (armv6m) is the only target in our matrix without a CLZ
/// instruction, so std's `u{8,16,32,64}::leading_zeros` /
/// `trailing_zeros` intrinsics lower to a branchful software
/// polynomial inside `core` itself. Any function that inlines one of
/// them inherits those branches — and on armv6m without IT-block
/// predication, conditional sub-with-borrow on primitives and subtle's
/// own primitive `ct_eq` also expand to short `b<cc>` sequences rather
/// than the conditional moves used on armv7m+/aarch64/x86_64.
///
/// These are upstream concerns the asm-grep gate can't fix here. The
/// taint-based ctgrind harness still catches them on its supported
/// targets. Removing entries from this list is a tracked follow-up:
/// once `fixed-bigint` ships branchless replacements for the affected
/// intrinsics, the corresponding row drops out.
const THUMBV6M_EXTRA_HELPERS: &[&str] = &[
    // `<u8/u16/u32/u64 as ConstBitPrimInt>::leading_zeros` /
    // `trailing_zeros`: forward to `core`'s intrinsic. Branchful on
    // armv6m (no CLZ). v0.4 path:
    // `const_num_traits::int::PrimBits`.
    r"\$LT\$u(?:8|16|32|64)\$.*const_num_traits\.\.int\.\.PrimBits.*(?:leading|trailing)_zeros",
    r"\$LT\$u(?:8|16|32|64)\$.*fixed_bigint\.\.const_numtraits\.\.ConstBitPrimInt.*(?:leading|trailing)_zeros",
    // `<u8/u16/u32/u64 as BorrowingSub>::borrowing_sub`: the
    // `||` over two overflow flags compiles to a short conditional
    // branch on armv6m. CT-safe everywhere with IT or cmov.
    r"\$LT\$u(?:8|16|32|64)\$.*const_num_traits\.\.ops\.\.carrying\.\.BorrowingSub.*13borrowing_sub",
    r"\$LT\$u(?:8|16|32|64)\$.*fixed_bigint\.\.const_numtraits\.\.ConstBorrowingSub.*13borrowing_sub",
    // `OverflowingShl` / `OverflowingShr` for FixedUInt: the per-limb
    // shift body uses `<core::ops::Shl<usize>>` via a generic helper
    // whose innermost operation on armv6m is a primitive
    // `leading_zeros` inline (same root cause as the others above).
    r"const_num_traits\.\.ops\.\.overflowing\.\.OverflowingSh(?:l|r).*fixed_bigint\.\.fixeduint\.\.FixedUInt",
    // subtle's primitive `<u{8,16,32,64} as ConstantTimeEq>::ct_eq` —
    // upstream impl, branchful on armv6m for the same IT/cmov reason.
    r"\$LT\$u(?:8|16|32|64)\$.*subtle\.\.ConstantTimeEq.*5ct_eq",
    // ConstPowerOfTwo for FixedUInt: `next_power_of_two` and
    // `ct_checked_next_power_of_two` inline the primitive
    // `leading_zeros` above and inherit its branches on armv6m.
    r"fixed_bigint9fixeduint17power_of_two_impl.*next_power_of_two",
    r"fixed_bigint9fixeduint.*FixedUInt.*ct_checked_next_power_of_two",
    // HeaplessBigInt's `NextPowerOfTwo::{next,wrapping_next}_power_of_two`
    // share the branchless `ct_next_pow2` helper, whose `leading_zeros`
    // lowers to armv6m software CLZ — same root cause as the FixedUInt row
    // above. With both callers present LLVM outlines `ct_next_pow2` into its
    // own symbol (with one caller it inlined into the trait method), so both
    // the trait-method and the free-helper symbol are attested here.
    r"fixed_bigint8heapless12power_of_two.*NextPowerOfTwo",
    r"fixed_bigint8heapless12power_of_two12ct_next_pow2",
    // compiler_builtins' software division — pulled in transitively
    // by the armv6m `leading_zeros` polynomial. Branchful on size.
    r"compiler_builtins3int.*specialized_div_rem",
    // compiler-rt runtime helpers only emitted on armv6m because the
    // ISA lacks the underlying instruction:
    //   __clzsi2 / __clzdi2  — software CLZ (no `clz` on armv6m)
    //   __udivmodsi4         — software u32 division (no `udiv`)
    //   __aeabi_llsl / llsr  — i64 shifts (no native 64-bit shifts)
    // Each is branchful on its count or magnitude operand, which is a
    // public parameter at every callsite we reach them through.
    r"^__clz[sd]i2$",
    r"^__udivmodsi4$",
    r"^__aeabi_l?ls[lr]$",
    // FixedUInt ops whose borrow or comparison result becomes a bool through
    // a branch (`cmp; movs #1; blo; movs #0`) once the primitive
    // `borrowing_sub` above is inlined into them.
    NO_SELECT_FIXEDUINT_CMP,
    NO_SELECT_FIXEDUINT_SUB,
    r"fixed_bigint9fixeduint13abs_diff_impl.*AbsDiff",
    r"fixed_bigint9fixeduint17power_of_two_impl.*IsPowerOfTwo",
];

const NO_SELECT_FIXEDUINT_CMP: &str =
    r"fixed_bigint\.\.fixeduint\.\.FixedUInt.*core\.\.cmp\.\.Ord\$GT\$3cmp";
const NO_SELECT_FIXEDUINT_SUB: &str =
    r"fixed_bigint9fixeduint12add_sub_impl.*(?:SaturatingSub|OverflowingSub)";

/// AVR-specific extras layered onto `HELPER_ALLOWLIST`. AVR has no
/// conditional select and an 8-bit word, so it carries thumbv6m's
/// bool-materialisation branches on every limb plus multi-byte carry and
/// compare chains (`cp; cpc; brlo`).
const AVR_EXTRA_HELPERS: &[&str] = &[
    NO_SELECT_FIXEDUINT_CMP,
    NO_SELECT_FIXEDUINT_SUB,
    r"fixed_bigint9fixeduint12add_sub_impl.*(?:SaturatingAdd|OverflowingAdd)",
    r"fixed_bigint9fixeduint13abs_diff_impl.*AbsDiff",
    r"fixed_bigint9fixeduint13midpoint_impl.*Midpoint",
    r"fixed_bigint9fixeduint17power_of_two_impl.*(?:IsPowerOfTwo|next_power_of_two)",
    r"fixed_bigint9fixeduint.*FixedUInt.*ct_checked_next_power_of_two",
    // subtle's primitive `ct_eq`: sign bit of the folded word tested by branch.
    r"\$LT\$u(?:8|16|32|64)\$.*subtle\.\.ConstantTimeEq.*5ct_eq",
    // Panic formatting, entered only after a failed bounds check on a
    // public length (heapless slice helpers, `Range` indexing); never returns.
    r"^_ZN4core5slice5index16slice_index_fail",
];

/// Fixtures left out per target: the Ct guarantee does not cover these
/// (target, limb, op) combinations. Each is a value branch the backend emits
/// for lack of a conditional select; fixing them would cost codegen on the
/// targets that have one.
pub fn excluded_fixtures(triple: &str) -> &'static [&'static str] {
    match triple {
        // Only u64 limbs: double-word carry and compare lower to
        // `beq` on the high words. u32 limbs are covered.
        "riscv32imc-unknown-none-elf" | "riscv32imac-unknown-none-elf" => &[r"__u64__"],
        // Borrow-to-bool branch on every limb width.
        "thumbv6m-none-eabi" => &[
            r"^ct_fix__C__(?:borrowing|overflowing|wrapping)_sub__",
            r"^ct_fix__C__cios_mul_acc_row__u64__",
        ],
        "avr-none" => &[
            r"__u64__",
            // Accumulator-to-bool branch in the equality family.
            r"^ct_fix__H?A__(?:eq|is_one|is_zero)__",
            // At opt-level s, AVR lowers the final u8 acc_hi + carry
            // overflow to cp/brlo. Keep the u32 shift row covered.
            r"^ct_fix__C__cios_mul_acc_shift_row__u8__N16$",
            // Carry/borrow chains.
            r"^ct_fix__C__(?:borrowing_sub|carrying_add|overflowing_sub|wrapping_add|wrapping_sub|cios_mul_acc_row)__",
        ],
        _ => &[],
    }
}
