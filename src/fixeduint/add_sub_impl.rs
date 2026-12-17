use super::{
    FixedUInt, MachineWord, PanicReason, add_impl, add_with_carry, const_ct_select, maybe_panic_if,
    sub_impl, sub_with_borrow,
};
use crate::machineword::ConstMachineWord;
use const_num_traits::ops::ct::{CtCheckedAdd, CtCheckedSub};
use const_num_traits::{
    Bounded, CheckedAdd, CheckedSub, ConstZero, OverflowingAdd, OverflowingSub, Personality,
    PersonalityTag, SaturatingAdd, SaturatingSub, WrappingAdd, WrappingSub, Zero,
};

// Each constant offset lets the compiler write directly to the result
// without an intermediate copy of the left operand. Keep this separate
// from overflowing operations so the final carry can be discarded.
macro_rules! wrapping_words {
    ($a:ident, $b:ident, $op:path) => {{
        let mut out = <Self as ConstZero>::ZERO;
        let mut carry = false;
        macro_rules! limb {
            ($i:literal) => {
                (out.array[$i], carry) = $op($a.array[$i], $b.array[$i], carry);
            };
        }
        limb!(0);
        limb!(1);
        limb!(2);
        limb!(3);
        limb!(4);
        limb!(5);
        limb!(6);
        limb!(7);
        if N == 12 {
            limb!(8);
            limb!(9);
            limb!(10);
            limb!(11);
        }
        let _ = carry;
        out
    }};
}

c0nst::c0nst! {
    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> FixedUInt<T, N, P> {
        fn wrap_add_words(a: &Self, b: &Self) -> Self {
            wrapping_words!(a, b, const_num_traits::CarryingAdd::carrying_add)
        }

        fn wrap_sub_words(a: &Self, b: &Self) -> Self {
            wrapping_words!(a, b, const_num_traits::BorrowingSub::borrowing_sub)
        }
    }

    // Inline the four by-value wrappers so callers can reuse operand storage
    // and avoid copying the limb array into and out of a temporary.
    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> OverflowingAdd for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        #[inline(always)]
        fn overflowing_add(self, other: Self) -> (Self, bool) {
            let mut ret = self;
            let overflow = add_impl(&mut ret.array, &other.array);
            (ret, overflow)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> OverflowingSub for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        #[inline(always)]
        fn overflowing_sub(self, other: Self) -> (Self, bool) {
            let mut ret = self;
            let overflow = sub_impl(&mut ret.array, &other.array);
            (ret, overflow)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> WrappingAdd for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        #[inline(always)]
        fn wrapping_add(self, other: Self) -> Self {
            if matches!(N, 8 | 12) && core::mem::size_of::<T>() == 4 {
                Self::wrap_add_words(&self, &other)
            } else {
                <Self as OverflowingAdd>::overflowing_add(self, other).0
            }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> WrappingSub for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        #[inline(always)]
        fn wrapping_sub(self, other: Self) -> Self {
            if matches!(N, 8 | 12) && core::mem::size_of::<T>() == 4 {
                Self::wrap_sub_words(&self, &other)
            } else {
                <Self as OverflowingSub>::overflowing_sub(self, other).0
            }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> CheckedAdd for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn checked_add(self, other: Self) -> Option<Self> {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, other);
            if overflow { None } else { Some(res) }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> CheckedSub for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn checked_sub(self, other: Self) -> Option<Self> {
            let (res, overflow) = <Self as OverflowingSub>::overflowing_sub(self, other);
            if overflow { None } else { Some(res) }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> SaturatingAdd for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn saturating_add(self, other: Self) -> Self {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, other);
            match P::TAG {
                PersonalityTag::Nct => if overflow { <Self as Bounded>::max_value() } else { res },
                PersonalityTag::Ct => const_ct_select(res, <Self as Bounded>::max_value(), overflow as u8),
            }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> SaturatingSub for FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn saturating_sub(self, other: Self) -> Self {
            let (res, overflow) = <Self as OverflowingSub>::overflowing_sub(self, other);
            match P::TAG {
                PersonalityTag::Nct => if overflow { <Self as ConstZero>::ZERO } else { res },
                PersonalityTag::Ct => const_ct_select(res, <Self as ConstZero>::ZERO, overflow as u8),
            }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Add for FixedUInt<T, N, P> {
        type Output = Self;
        fn add(self, other: Self) -> Self {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, other);
            maybe_panic_if::<P>(overflow, PanicReason::Add);
            res
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Sub for FixedUInt<T, N, P> {
        type Output = Self;
        fn sub(self, other: Self) -> Self {
            let (res, overflow) = <Self as OverflowingSub>::overflowing_sub(self, other);
            maybe_panic_if::<P>(overflow, PanicReason::Sub);
            res
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Add<&'_ Self> for FixedUInt<T, N, P> {
        type Output = Self;
        fn add(self, other: &Self) -> Self {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, *other);
            maybe_panic_if::<P>(overflow, PanicReason::Add);
            res
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Add<FixedUInt<T, N, P>> for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn add(self, other: FixedUInt<T, N, P>) -> Self::Output {
            // Read `self.array` through the reference (no `*self`
            // deref-copy of the full FixedUInt). `other` is already
            // owned on this frame, so passing its array by ref is free.
            let (array, overflow) = add_with_carry(&self.array, &other.array, false);
            maybe_panic_if::<P>(overflow, PanicReason::Add);
            FixedUInt::from_array(array)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Add<Self> for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn add(self, other: Self) -> Self::Output {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, other);
            maybe_panic_if::<P>(overflow, PanicReason::Add);
            res
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Sub<&'_ Self> for FixedUInt<T, N, P> {
        type Output = Self;
        fn sub(self, other: &Self) -> Self {
            let (res, overflow) = <Self as OverflowingSub>::overflowing_sub(self, *other);
            maybe_panic_if::<P>(overflow, PanicReason::Sub);
            res
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Sub<FixedUInt<T, N, P>> for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn sub(self, other: FixedUInt<T, N, P>) -> Self::Output {
            let mut borrow = false;
            let array = sub_with_borrow(&self.array, &other.array, &mut borrow);
            maybe_panic_if::<P>(borrow, PanicReason::Sub);
            FixedUInt::from_array(array)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::Sub<Self> for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn sub(self, other: Self) -> Self::Output {
            let (res, borrow) = <Self as OverflowingSub>::overflowing_sub(self, other);
            maybe_panic_if::<P>(borrow, PanicReason::Sub);
            res
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::AddAssign<Self> for FixedUInt<T, N, P> {
        fn add_assign(&mut self, other: Self) {
            let mut array = self.array;
            let overflow = add_impl(&mut array, &other.array);
            maybe_panic_if::<P>(overflow, PanicReason::Add);
            self.array = array;
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::AddAssign<&'_ Self> for FixedUInt<T, N, P> {
        fn add_assign(&mut self, other: &Self) {
            let mut array = self.array;
            let overflow = add_impl(&mut array, &other.array);
            maybe_panic_if::<P>(overflow, PanicReason::Add);
            self.array = array;
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::SubAssign<Self> for FixedUInt<T, N, P> {
        fn sub_assign(&mut self, other: Self) {
            let mut array = self.array;
            let overflow = sub_impl(&mut array, &other.array);
            maybe_panic_if::<P>(overflow, PanicReason::Sub);
            self.array = array;
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> core::ops::SubAssign<&'_ Self> for FixedUInt<T, N, P> {
        fn sub_assign(&mut self, other: &Self) {
            let mut array = self.array;
            let overflow = sub_impl(&mut array, &other.array);
            maybe_panic_if::<P>(overflow, PanicReason::Sub);
            self.array = array;
        }
    }

    // --- Reference-receiver impls ------------------------------------------
    //
    // Mirror the by-value trait surface for `&Self` via the trait's
    // `type Output` — for Copy carriers like FixedUInt the body just
    // dereferences and delegates. Call sites can write
    // `(&x).checked_add(&y)` (or use a `T: CheckedAdd` bound where T is
    // `&FixedUInt`) without sprinkling derefs. The `Add<&FixedUInt> for
    // &FixedUInt` impls above supply `Output = FixedUInt<T,N,P>`.

    // Read-through-ref primitives. The bodies MUST NOT deref-copy — that
    // materialises the owned operand on the stack, defeating the CT /
    // Zeroize defense-in-depth reason `&T` is used in the first place
    // (nonce path in ed25519's CT sign, e.g. `Zeroizing<FixedUInt>` +
    // `.wrapping_add(&r)`). `add_with_carry` / `sub_with_borrow` take
    // `&[T; N]` and produce a fresh `[T; N]`; each `self.array[i]` /
    // `other.array[i]` read is a per-limb Copy of `T`, not of the whole
    // FixedUInt. `Checked*` / `Saturating*` for `&FixedUInt` below
    // delegate here to inherit the same read-through-ref behaviour.
    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> OverflowingAdd for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn overflowing_add(self, other: Self) -> (FixedUInt<T, N, P>, bool) {
            let (array, overflow) = add_with_carry(&self.array, &other.array, false);
            (FixedUInt::from_array(array), overflow)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> OverflowingSub for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn overflowing_sub(self, other: Self) -> (FixedUInt<T, N, P>, bool) {
            let mut borrow = false;
            let array = sub_with_borrow(&self.array, &other.array, &mut borrow);
            (FixedUInt::from_array(array), borrow)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> WrappingAdd for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn wrapping_add(self, other: Self) -> FixedUInt<T, N, P> {
            let (array, _carry) = add_with_carry(&self.array, &other.array, false);
            FixedUInt::from_array(array)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> WrappingSub for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn wrapping_sub(self, other: Self) -> FixedUInt<T, N, P> {
            let mut borrow = false;
            let array = sub_with_borrow(&self.array, &other.array, &mut borrow);
            FixedUInt::from_array(array)
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> CheckedAdd for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn checked_add(self, other: Self) -> Option<FixedUInt<T, N, P>> {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, other);
            if overflow { None } else { Some(res) }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> CheckedSub for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn checked_sub(self, other: Self) -> Option<FixedUInt<T, N, P>> {
            let (res, borrow) = <Self as OverflowingSub>::overflowing_sub(self, other);
            if borrow { None } else { Some(res) }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> SaturatingAdd for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn saturating_add(self, other: Self) -> FixedUInt<T, N, P> {
            let (res, overflow) = <Self as OverflowingAdd>::overflowing_add(self, other);
            if overflow {
                <FixedUInt<T, N, P> as Bounded>::max_value()
            } else {
                res
            }
        }
    }

    c0nst impl<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality> SaturatingSub for &FixedUInt<T, N, P> {
        type Output = FixedUInt<T, N, P>;
        fn saturating_sub(self, other: Self) -> FixedUInt<T, N, P> {
            let (res, borrow) = <Self as OverflowingSub>::overflowing_sub(self, other);
            if borrow {
                <FixedUInt<T, N, P> as Zero>::zero()
            } else {
                res
            }
        }
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::ops::overflowing::OverflowingAdd
    for FixedUInt<T, N, P>
{
    fn overflowing_add(&self, other: &Self) -> (Self, bool) {
        <&Self as OverflowingAdd>::overflowing_add(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::WrappingAdd
    for FixedUInt<T, N, P>
{
    fn wrapping_add(&self, other: &Self) -> Self {
        <&Self as WrappingAdd>::wrapping_add(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::CheckedAdd for FixedUInt<T, N, P> {
    fn checked_add(&self, other: &Self) -> Option<Self> {
        <&Self as CheckedAdd>::checked_add(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::ops::saturating::SaturatingAdd
    for FixedUInt<T, N, P>
{
    fn saturating_add(&self, other: &Self) -> Self {
        <&Self as SaturatingAdd>::saturating_add(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::ops::overflowing::OverflowingSub
    for FixedUInt<T, N, P>
{
    fn overflowing_sub(&self, other: &Self) -> (Self, bool) {
        <&Self as OverflowingSub>::overflowing_sub(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::WrappingSub
    for FixedUInt<T, N, P>
{
    fn wrapping_sub(&self, other: &Self) -> Self {
        <&Self as WrappingSub>::wrapping_sub(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::CheckedSub for FixedUInt<T, N, P> {
    fn checked_sub(&self, other: &Self) -> Option<Self> {
        <&Self as CheckedSub>::checked_sub(self, other)
    }
}

#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::ops::saturating::SaturatingSub
    for FixedUInt<T, N, P>
{
    fn saturating_sub(&self, other: &Self) -> Self {
        <&Self as SaturatingSub>::saturating_sub(self, other)
    }
}

/// Note: This is marked deprecated, but still used by PrimInt
#[cfg(feature = "num-traits")]
impl<T: MachineWord, const N: usize, P: Personality> num_traits::Saturating for FixedUInt<T, N, P> {
    fn saturating_add(self, other: Self) -> Self {
        <Self as SaturatingAdd>::saturating_add(self, other)
    }

    fn saturating_sub(self, other: Self) -> Self {
        <Self as SaturatingSub>::saturating_sub(self, other)
    }
}

// ── CtCheckedAdd / CtCheckedSub (masked-return checked arithmetic) ───
//
// Delegate to the existing `OverflowingAdd`/`OverflowingSub` impls (which
// already cover both personalities branchlessly via `add_impl`/`sub_impl`),
// then wrap the `(Self, bool)` into a `CtOption<Self>` by converting the
// overflow flag to a `Choice`. Same shape upstream uses for the primitives.
impl<T: MachineWord, const N: usize, P: Personality> CtCheckedAdd for FixedUInt<T, N, P> {
    fn ct_checked_add(&self, v: &Self) -> subtle::CtOption<Self> {
        let (val, overflow) = <&Self as OverflowingAdd>::overflowing_add(self, v);
        subtle::CtOption::new(val, subtle::Choice::from(!overflow as u8))
    }
}

impl<T: MachineWord, const N: usize, P: Personality> CtCheckedSub for FixedUInt<T, N, P> {
    fn ct_checked_sub(&self, v: &Self) -> subtle::CtOption<Self> {
        let (val, overflow) = <&Self as OverflowingSub>::overflowing_sub(self, v);
        subtle::CtOption::new(val, subtle::Choice::from(!overflow as u8))
    }
}

#[cfg(test)]
// Coverage tests deliberately exercise every ref/value combination of
// `Add`/`Sub` (see `test_add_combinations`, `test_sub_combinations`).
#[allow(clippy::op_ref)]
mod tests {
    use super::*;
    use crate::machineword::ConstMachineWord;
    use const_num_traits::Bounded;
    use const_num_traits::{
        CheckedAdd, CheckedSub, OverflowingAdd, OverflowingSub, WrappingAdd, WrappingSub,
    };

    #[test]
    fn wrapping_words_match_overflowing_results() {
        fn check<const N: usize>() {
            let max = FixedUInt::<u32, N, const_num_traits::Ct>::from_array([u32::MAX; N]);
            let one = FixedUInt::from(1u32);
            let zero = FixedUInt::from(0u32);
            let pattern = FixedUInt::from_array(core::array::from_fn(|i| 1u32 << i));
            for (a, b) in [(max, one), (zero, one), (pattern, max), (max, pattern)] {
                assert_eq!(
                    WrappingAdd::wrapping_add(a, b),
                    OverflowingAdd::overflowing_add(a, b).0
                );
                assert_eq!(
                    WrappingSub::wrapping_sub(a, b),
                    OverflowingSub::overflowing_sub(a, b).0
                );
            }
        }

        check::<8>();
        check::<12>();
    }

    c0nst::c0nst! {
        /// Test wrapper for OverflowingAdd
        pub c0nst fn const_overflowing_add<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: &FixedUInt<T, N, P>,
            b: &FixedUInt<T, N, P>
        ) -> (FixedUInt<T, N, P>, bool) {
            <FixedUInt<T, N, P> as OverflowingAdd>::overflowing_add(*a, *b)
        }

        /// Test wrapper for OverflowingSub
        pub c0nst fn const_overflowing_sub<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: &FixedUInt<T, N, P>,
            b: &FixedUInt<T, N, P>
        ) -> (FixedUInt<T, N, P>, bool) {
            <FixedUInt<T, N, P> as OverflowingSub>::overflowing_sub(*a, *b)
        }

        /// Test wrapper for const Add
        pub c0nst fn const_add<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: FixedUInt<T, N, P>,
            b: FixedUInt<T, N, P>
        ) -> FixedUInt<T, N, P> {
            a + b
        }

        /// Test wrapper for const Sub
        pub c0nst fn const_sub<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: FixedUInt<T, N, P>,
            b: FixedUInt<T, N, P>
        ) -> FixedUInt<T, N, P> {
            a - b
        }

        /// Test wrapper for WrappingAdd
        pub c0nst fn const_wrapping_add<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: &FixedUInt<T, N, P>,
            b: &FixedUInt<T, N, P>
        ) -> FixedUInt<T, N, P> {
            <FixedUInt<T, N, P> as WrappingAdd>::wrapping_add(*a, *b)
        }

        /// Test wrapper for WrappingSub
        pub c0nst fn const_wrapping_sub<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: &FixedUInt<T, N, P>,
            b: &FixedUInt<T, N, P>
        ) -> FixedUInt<T, N, P> {
            <FixedUInt<T, N, P> as WrappingSub>::wrapping_sub(*a, *b)
        }

        /// Test wrapper for CheckedAdd
        pub c0nst fn const_checked_add<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: &FixedUInt<T, N, P>,
            b: &FixedUInt<T, N, P>
        ) -> Option<FixedUInt<T, N, P>> {
            <FixedUInt<T, N, P> as CheckedAdd>::checked_add(*a, *b)
        }

        /// Test wrapper for CheckedSub
        pub c0nst fn const_checked_sub<T: [c0nst] ConstMachineWord + MachineWord, const N: usize, P: Personality>(
            a: &FixedUInt<T, N, P>,
            b: &FixedUInt<T, N, P>
        ) -> Option<FixedUInt<T, N, P>> {
            <FixedUInt<T, N, P> as CheckedSub>::checked_sub(*a, *b)
        }
    }

    #[test]
    fn test_add_combinations() {
        let a = FixedUInt::<u8, 2>::from(12u8);
        let b = FixedUInt::<u8, 2>::from(3u8);
        let expected = FixedUInt::<u8, 2>::from(15u8);

        // value + value
        assert_eq!(a + b, expected);
        // value + ref
        assert_eq!(a + &b, expected);
        // ref + value
        assert_eq!(&a + b, expected);
        // ref + ref
        assert_eq!(&a + &b, expected);
    }

    #[test]
    fn test_sub_combinations() {
        let a = FixedUInt::<u8, 2>::from(15u8);
        let b = FixedUInt::<u8, 2>::from(3u8);
        let expected = FixedUInt::<u8, 2>::from(12u8);

        // value - value
        assert_eq!(a - b, expected);
        // value - ref
        assert_eq!(a - &b, expected);
        // ref - value
        assert_eq!(&a - b, expected);
        // ref - ref
        assert_eq!(&a - &b, expected);
    }

    #[test]
    fn test_const_overflowing_add() {
        // No overflow
        let a = FixedUInt::<u8, 2>::from(12u8);
        let b = FixedUInt::<u8, 2>::from(3u8);
        let (result, overflow) = const_overflowing_add(&a, &b);
        assert_eq!(result, FixedUInt::<u8, 2>::from(15u8));
        assert!(!overflow);

        // With overflow: max + max wraps to max-1 with overflow
        let a = <FixedUInt<u8, 2> as Bounded>::max_value();
        let b = <FixedUInt<u8, 2> as Bounded>::max_value();
        let (result, overflow) = const_overflowing_add(&a, &b);
        // 0xFFFF + 0xFFFF = 0x1FFFE, which wraps to 0xFFFE with overflow
        assert_eq!(result, FixedUInt::<u8, 2>::from(u16::MAX - 1));
        assert!(overflow);

        // Max value overflow
        let max = <FixedUInt<u8, 2> as Bounded>::max_value();
        let one = FixedUInt::<u8, 2>::from(1u8);
        let (_, overflow) = const_overflowing_add(&max, &one);
        assert!(overflow);

        #[cfg(feature = "nightly")]
        {
            const A: FixedUInt<u8, 2> = FixedUInt::from_array([12, 0]);
            const B: FixedUInt<u8, 2> = FixedUInt::from_array([3, 0]);
            const RESULT: (FixedUInt<u8, 2>, bool) = const_overflowing_add(&A, &B);
            assert_eq!(RESULT.0.array, [15, 0]);
            assert!(!RESULT.1);
        }
    }

    #[test]
    fn test_const_overflowing_sub() {
        // No overflow
        let a = FixedUInt::<u8, 2>::from(15u8);
        let b = FixedUInt::<u8, 2>::from(3u8);
        let (result, overflow) = const_overflowing_sub(&a, &b);
        assert_eq!(result, FixedUInt::<u8, 2>::from(12u8));
        assert!(!overflow);

        // With underflow
        let a = FixedUInt::<u8, 2>::from(0u8);
        let b = FixedUInt::<u8, 2>::from(1u8);
        let (_, overflow) = const_overflowing_sub(&a, &b);
        assert!(overflow);

        #[cfg(feature = "nightly")]
        {
            const A: FixedUInt<u8, 2> = FixedUInt::from_array([15, 0]);
            const B: FixedUInt<u8, 2> = FixedUInt::from_array([3, 0]);
            const RESULT: (FixedUInt<u8, 2>, bool) = const_overflowing_sub(&A, &B);
            assert_eq!(RESULT.0.array, [12, 0]);
            assert!(!RESULT.1);
        }
    }

    #[test]
    fn test_const_add_op() {
        let a = FixedUInt::<u8, 2>::from(12u8);
        let b = FixedUInt::<u8, 2>::from(3u8);
        let result = const_add(a, b);
        assert_eq!(result, FixedUInt::<u8, 2>::from(15u8));

        // Test with u32 word type
        let a = FixedUInt::<u32, 2>::from(100u32);
        let b = FixedUInt::<u32, 2>::from(200u32);
        let result = const_add(a, b);
        assert_eq!(result, FixedUInt::<u32, 2>::from(300u32));

        #[cfg(feature = "nightly")]
        {
            const A: FixedUInt<u8, 2> = FixedUInt::from_array([12, 0]);
            const B: FixedUInt<u8, 2> = FixedUInt::from_array([3, 0]);
            const RESULT: FixedUInt<u8, 2> = const_add(A, B);
            assert_eq!(RESULT.array, [15, 0]);
        }
    }

    #[test]
    fn test_const_sub_op() {
        let a = FixedUInt::<u8, 2>::from(15u8);
        let b = FixedUInt::<u8, 2>::from(3u8);
        let result = const_sub(a, b);
        assert_eq!(result, FixedUInt::<u8, 2>::from(12u8));

        // Test with u32 word type
        let a = FixedUInt::<u32, 2>::from(300u32);
        let b = FixedUInt::<u32, 2>::from(100u32);
        let result = const_sub(a, b);
        assert_eq!(result, FixedUInt::<u32, 2>::from(200u32));

        #[cfg(feature = "nightly")]
        {
            const A: FixedUInt<u8, 2> = FixedUInt::from_array([15, 0]);
            const B: FixedUInt<u8, 2> = FixedUInt::from_array([3, 0]);
            const RESULT: FixedUInt<u8, 2> = const_sub(A, B);
            assert_eq!(RESULT.array, [12, 0]);
        }
    }

    #[test]
    fn test_const_wrapping_checked() {
        // Test wrapping_add without overflow
        let a = FixedUInt::<u8, 2>::from(100u8);
        let b = FixedUInt::<u8, 2>::from(50u8);
        let result = const_wrapping_add(&a, &b);
        assert_eq!(result, FixedUInt::<u8, 2>::from(150u8));

        // Test wrapping_add with overflow
        let max = <FixedUInt<u8, 2> as Bounded>::max_value();
        let one = FixedUInt::<u8, 2>::from(1u8);
        let result = const_wrapping_add(&max, &one);
        assert_eq!(result, FixedUInt::<u8, 2>::from(0u8));

        // Test wrapping_sub without overflow
        let a = FixedUInt::<u8, 2>::from(100u8);
        let b = FixedUInt::<u8, 2>::from(50u8);
        let result = const_wrapping_sub(&a, &b);
        assert_eq!(result, FixedUInt::<u8, 2>::from(50u8));

        // Test wrapping_sub with underflow
        let zero = FixedUInt::<u8, 2>::from(0u8);
        let one = FixedUInt::<u8, 2>::from(1u8);
        let result = const_wrapping_sub(&zero, &one);
        assert_eq!(result, <FixedUInt::<u8, 2> as Bounded>::max_value());

        // Test checked_add without overflow
        let a = FixedUInt::<u8, 2>::from(100u8);
        let b = FixedUInt::<u8, 2>::from(50u8);
        let result = const_checked_add(&a, &b);
        assert_eq!(result, Some(FixedUInt::<u8, 2>::from(150u8)));

        // Test checked_add with overflow
        let max = <FixedUInt<u8, 2> as Bounded>::max_value();
        let one = FixedUInt::<u8, 2>::from(1u8);
        let result = const_checked_add(&max, &one);
        assert_eq!(result, None);

        // Test checked_sub without overflow
        let a = FixedUInt::<u8, 2>::from(100u8);
        let b = FixedUInt::<u8, 2>::from(50u8);
        let result = const_checked_sub(&a, &b);
        assert_eq!(result, Some(FixedUInt::<u8, 2>::from(50u8)));

        // Test checked_sub with underflow
        let zero = FixedUInt::<u8, 2>::from(0u8);
        let one = FixedUInt::<u8, 2>::from(1u8);
        let result = const_checked_sub(&zero, &one);
        assert_eq!(result, None);

        #[cfg(feature = "nightly")]
        {
            const A: FixedUInt<u8, 2> = FixedUInt::from_array([100, 0]);
            const B: FixedUInt<u8, 2> = FixedUInt::from_array([50, 0]);

            const WRAP_ADD: FixedUInt<u8, 2> = const_wrapping_add(&A, &B);
            const WRAP_SUB: FixedUInt<u8, 2> = const_wrapping_sub(&A, &B);
            const CHECK_ADD: Option<FixedUInt<u8, 2>> = const_checked_add(&A, &B);
            const CHECK_SUB: Option<FixedUInt<u8, 2>> = const_checked_sub(&A, &B);

            assert_eq!(WRAP_ADD.array, [150, 0]);
            assert_eq!(WRAP_SUB.array, [50, 0]);
            assert!(CHECK_ADD.is_some());
            assert!(CHECK_SUB.is_some());

            const MAX: FixedUInt<u8, 2> = FixedUInt::from_array([255, 255]);
            const ONE: FixedUInt<u8, 2> = FixedUInt::from_array([1, 0]);
            const CHECK_ADD_OVERFLOW: Option<FixedUInt<u8, 2>> = const_checked_add(&MAX, &ONE);
            assert!(CHECK_ADD_OVERFLOW.is_none());
        }
    }

    #[test]
    fn ct_checked_add_masks_overflow() {
        use CtCheckedAdd;
        type U16 = FixedUInt<u8, 2>;
        let a = U16::from(100u8);
        let b = U16::from(50u8);
        let ok = a.ct_checked_add(&b);
        assert!(bool::from(ok.is_some()));
        assert_eq!(ok.unwrap(), U16::from(150u8));
        // Overflow case: MAX + 1
        let max = <U16 as const_num_traits::Bounded>::max_value();
        let one = U16::from(1u8);
        let bad = max.ct_checked_add(&one);
        assert!(!bool::from(bad.is_some()));
    }

    #[test]
    fn ct_checked_sub_masks_underflow() {
        use CtCheckedSub;
        type U16 = FixedUInt<u8, 2>;
        let ok = U16::from(100u8).ct_checked_sub(&U16::from(50u8));
        assert!(bool::from(ok.is_some()));
        assert_eq!(ok.unwrap(), U16::from(50u8));
        // Underflow: 0 - 1
        let bad = U16::from(0u8).ct_checked_sub(&U16::from(1u8));
        assert!(!bool::from(bad.is_some()));
    }
}
