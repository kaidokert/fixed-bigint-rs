//! `num_traits` bridge for `HeaplessBigInt` (feature = "num-traits").
//!
//! Thin forwards onto the const-num-traits identity/bounds impls plus
//! byte-based primitive extraction, mirroring `FixedUInt`'s bridge so a
//! `HeaplessBigInt` satisfies the classic `num_traits` bounds
//! (`Zero`/`One`/`Bounded`/`NumCast`/`ToPrimitive`/`FromPrimitive`). All
//! are personality-generic — no `Nct` gate, matching `FixedUInt`.

use super::HeaplessBigInt;
use crate::MachineWord;
use const_num_traits::{Bounded, CarryingMul, ConstOne, ConstZero, Nct, Personality, Zero};

impl<T: MachineWord, const CAP: usize, P: Personality> num_traits::Zero
    for HeaplessBigInt<T, CAP, P>
{
    fn zero() -> Self {
        <Self as ConstZero>::ZERO
    }

    fn is_zero(&self) -> bool {
        <Self as Zero>::is_zero(self)
    }
}

// `num_traits::One: Mul<Self>`, and heapless multiplication needs
// `CarryingMul` on the word (unlike `FixedUInt`, which widens via
// `DoubleWord`), so this impl carries the same bound its `Mul` does.
impl<T: MachineWord + CarryingMul<Unsigned = T, Output = T>, const CAP: usize, P: Personality>
    num_traits::One for HeaplessBigInt<T, CAP, P>
{
    fn one() -> Self {
        <Self as ConstOne>::ONE
    }
}

impl<T: MachineWord, const CAP: usize, P: Personality> num_traits::Bounded
    for HeaplessBigInt<T, CAP, P>
{
    fn min_value() -> Self {
        <Self as Bounded>::min_value()
    }

    fn max_value() -> Self {
        <Self as Bounded>::max_value()
    }
}

impl<T: MachineWord, const CAP: usize, P: Personality> num_traits::ToPrimitive
    for HeaplessBigInt<T, CAP, P>
{
    fn to_i64(&self) -> Option<i64> {
        self.to_u64().and_then(|v| i64::try_from(v).ok())
    }

    fn to_u64(&self) -> Option<u64> {
        let word_size = core::mem::size_of::<T>();
        let len = self.len as usize;
        // Words that can reach the low 64 bits.
        let iter_limit = core::cmp::min(8 / word_size, len);
        // Anything set above bit 63 overflows a u64. Limbs beyond `len` are
        // zero by the zero-tail invariant, so scanning `iter_limit..len`
        // is enough.
        if self.limbs[iter_limit..len]
            .iter()
            .any(|w| !super::is_zero(w))
        {
            return None;
        }
        let mut ret: u64 = 0;
        for (i, word) in self.limbs.iter().take(iter_limit).enumerate() {
            let bytes = word.to_le_bytes();
            for (j, &byte) in bytes.as_ref().iter().enumerate() {
                let bit_shift = (i * word_size + j) * 8;
                if bit_shift < 64 {
                    ret |= (byte as u64) << bit_shift;
                }
            }
        }
        Some(ret)
    }
}

impl<T: MachineWord, const CAP: usize, P: Personality> num_traits::FromPrimitive
    for HeaplessBigInt<T, CAP, P>
{
    fn from_i64(input: i64) -> Option<Self> {
        u64::try_from(input).ok().and_then(Self::from_u64)
    }

    fn from_u64(input: u64) -> Option<Self> {
        // Reject values the carrier can't hold. When `max` itself overflows
        // a u64 the carrier is >= 64 bits wide, so every u64 fits.
        if let Some(max) =
            num_traits::ToPrimitive::to_u64(&<Self as num_traits::Bounded>::max_value())
            && input > max
        {
            return None;
        }
        // Construct at natural width: trim trailing zero bytes so a small
        // value in a small-`CAP` carrier stays in bounds. (Unlike `From`,
        // which asserts on oversize — the trait contract here is to return
        // `None`, never panic, and the size check above already did that.)
        let bytes = input.to_le_bytes();
        let mut sig = bytes.len();
        while sig > 0 && bytes[sig - 1] == 0 {
            sig -= 1;
        }
        Some(Self::from_le_bytes(&bytes[..sig]))
    }
}

impl<T: MachineWord, const CAP: usize, P: Personality> num_traits::NumCast
    for HeaplessBigInt<T, CAP, P>
{
    fn from<X: num_traits::ToPrimitive>(arg: X) -> Option<Self> {
        <Self as num_traits::FromPrimitive>::from_u64(arg.to_u64()?)
    }
}

// Marker: an unsigned `Num`. Nct-only, since `Num` (via `from_str_radix`) is.
impl<T, const CAP: usize> num_traits::Unsigned for HeaplessBigInt<T, CAP, Nct> where
    T: MachineWord + CarryingMul<Unsigned = T, Output = T>
{
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::{FromPrimitive, ToPrimitive};

    type H32x8 = HeaplessBigInt<u32, 8>; // 256-bit carrier

    // The 32-bit foundation surface (Zero/One/Bounded/NumCast, round-trip and
    // overflow) is covered for both carriers in tests/carrier_num_traits.rs.
    // These two exercise heapless behavior the fixed-width harness can't reach.

    #[test]
    fn from_u64_is_natural_width() {
        // A small value in a wide carrier constructs at its own width, not CAP.
        use const_num_traits::BitsPrecision;
        let small = H32x8::from_u64(1).unwrap();
        assert_eq!(small.bits_precision(), 32); // one u32 limb, not 8
    }

    #[test]
    fn wide_value_roundtrip() {
        // Values wider than 32 bits round-trip via multi-limb u64 assembly in
        // a carrier wide enough to hold them.
        for v in [0x1_0000_0000u64, 0x1234_5678_9ABC, 0xFFFF_FFFF_FFFF_FFFF] {
            assert_eq!(H32x8::from_u64(v).unwrap().to_u64(), Some(v));
        }
        // The 256-bit max exceeds u64, so to_u64 saturates to None — the
        // branch from_u64 relies on to accept every u64 above.
        assert_eq!(<H32x8 as num_traits::Bounded>::max_value().to_u64(), None);
    }
}
