//! `PowerOfTwoOps` for `HeaplessBigInt`.
//!
//! The proof's exponent is not tied to the operand's width, so every op works
//! at `self`'s width: an exponent at or past it divides to zero, leaves the
//! remainder as `self`, and makes the next multiple overflow unless `self` is
//! zero. `next_multiple_of_pow2` panics on that overflow under Nct and wraps
//! under Ct, like `+`.

use super::HeaplessBigInt;
use super::arith::max_at_len;
use super::shift::shr_wp;
use crate::MachineWord;
use const_num_traits::{
    BitPos16, HasBitPos, Personality, PersonalityTag, PowerOfTwo, PowerOfTwoOps, Zero,
};

// The width varies by value; `BitPos16` holds every position up to 65535 bits.
impl<T: MachineWord, const CAP: usize, P: Personality> HasBitPos for HeaplessBigInt<T, CAP, P> {
    type BitPos = BitPos16;
}

impl<T: MachineWord, const CAP: usize, P: Personality> HeaplessBigInt<T, CAP, P> {
    /// `2^exp - 1` at `self`'s width, all ones when `exp` reaches it.
    fn low_mask(&self, exp: u32) -> Self {
        let ones = max_at_len::<T, CAP, P>(self.len);
        ones ^ (ones << exp as usize)
    }
}

impl<T: MachineWord, const CAP: usize, P: Personality> PowerOfTwoOps for HeaplessBigInt<T, CAP, P> {
    type Output = Self;

    fn div_pow2(self, p: PowerOfTwo<Self>) -> Self {
        // Nct `>>` drops whole limbs from `len`; Ct `>>` keeps it.
        match P::TAG {
            PersonalityTag::Ct => self >> p.exp() as usize,
            PersonalityTag::Nct => shr_wp(self, p.exp() as usize),
        }
    }

    fn rem_pow2(self, p: PowerOfTwo<Self>) -> Self {
        self & self.low_mask(p.exp())
    }

    fn is_multiple_of_pow2(self, p: PowerOfTwo<Self>) -> bool {
        <Self as Zero>::is_zero(&(self & self.low_mask(p.exp())))
    }

    fn next_multiple_of_pow2(self, p: PowerOfTwo<Self>) -> Self {
        let mask = self.low_mask(p.exp());
        (self + mask) & !mask
    }

    fn checked_next_multiple_of_pow2(self, p: PowerOfTwo<Self>) -> Option<Self> {
        let mask = self.low_mask(p.exp());
        self.checked_add(&mask).map(|s| s & !mask)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use const_num_traits::{Ct, Nct};

    type H = HeaplessBigInt<u32, 4, Nct>;
    type HCt = HeaplessBigInt<u32, 4, Ct>;

    #[test]
    fn proof_wider_than_operand() {
        let p40 = PowerOfTwo::new_checked(H::from(1u64 << 40)).unwrap();
        assert_eq!(p40.exp(), 40);
        let narrow = H::from(100u32);
        assert_eq!(narrow.len(), 1);
        assert_eq!(narrow.div_pow2(p40), H::from(0u8));
        assert_eq!(narrow.rem_pow2(p40), narrow);
        assert!(!narrow.is_multiple_of_pow2(p40));
        assert!(H::from(0u8).is_multiple_of_pow2(p40));
        assert_eq!(narrow.checked_next_multiple_of_pow2(p40), None);
        assert_eq!(H::from(0u8).next_multiple_of_pow2(p40), H::from(0u8));
    }

    #[test]
    fn proof_narrower_than_operand() {
        let p16 = PowerOfTwo::new_checked(H::from(16u8)).unwrap();
        let wide = H::from(u64::MAX);
        assert_eq!(wide.rem_pow2(p16), H::from(15u8));
        assert_eq!(wide.div_pow2(p16), H::from(u64::MAX >> 4));
        assert_eq!(wide.checked_next_multiple_of_pow2(p16), None);
        assert_eq!(
            H::from(u64::MAX - 20).next_multiple_of_pow2(p16),
            H::from(u64::MAX - 15)
        );
    }

    #[test]
    fn div_keeps_operand_width() {
        let p32 = PowerOfTwo::new_checked(H::from(1u64 << 32)).unwrap();
        let v = H::from(u64::MAX);
        assert_eq!(v.div_pow2(p32).len(), v.len());
        assert_eq!(v.div_pow2(p32), H::from(u32::MAX));
        let p40 = PowerOfTwo::new_checked(H::from(1u64 << 40)).unwrap();
        assert_eq!(H::from(100u32).div_pow2(p40).len(), 1);
        let c32 = PowerOfTwo::new_checked(HCt::from(1u64 << 32)).unwrap();
        assert_eq!(HCt::from(u64::MAX).div_pow2(c32).len(), 2);
    }

    #[test]
    #[should_panic]
    fn nct_next_multiple_overflow_panics() {
        let p40 = PowerOfTwo::new_checked(H::from(1u64 << 40)).unwrap();
        let _ = H::from(100u32).next_multiple_of_pow2(p40);
    }

    #[test]
    fn ct_matches_nct_and_wraps() {
        let p16 = PowerOfTwo::new_checked(HCt::from(16u8)).unwrap();
        let v = HCt::from(100u32);
        assert_eq!(v.div_pow2(p16), HCt::from(6u8));
        assert_eq!(v.rem_pow2(p16), HCt::from(4u8));
        assert_eq!(v.next_multiple_of_pow2(p16), HCt::from(112u8));
        let p40 = PowerOfTwo::new_checked(HCt::from(1u64 << 40)).unwrap();
        assert_eq!(v.next_multiple_of_pow2(p40), HCt::from(0u8));
        assert_eq!(v.checked_next_multiple_of_pow2(p40), None);
    }
}
