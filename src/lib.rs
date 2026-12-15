// Copyright 2021 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#![no_std]
#![cfg_attr(
    feature = "nightly",
    feature(
        const_trait_impl,
        const_ops,
        const_cmp,
        const_convert,
        const_default,
        const_clone,
        const_index,
        generic_const_exprs,
        const_unsigned_bigint_helpers,
        widening_mul
    )
)]
#![cfg_attr(feature = "nightly", allow(incomplete_features))]

//! A fixed-size big integer implementation, unsigned only.
//!
//! `FixedUInt<T, N>` is `N` limbs of a primitive `T` (`u8`/`u16`/`u32`/`u64`).
//!
//! Basic usage:
//! ```
//! use fixed_bigint::FixedUInt;
//!
//! let a : FixedUInt<u8,2> = 200u8.into();
//! assert_eq!( a + a , 400u16.into() );
//! assert_eq!( a * &100u8.into(), 20000u16.into() )
//! ```
//!
//! With the `num-traits` feature (default), `FixedUInt` also implements
//! `num_integer::Integer` and the `num_traits::PrimInt` bundle:
//! ```
//! # #[cfg(feature = "num-traits")] {
//! use fixed_bigint::FixedUInt;
//! use num_integer::Integer;
//!
//! let a : FixedUInt<u8,2> = 400u16.into();
//! assert_eq!( a.is_multiple_of( &(8u8.into()) ) , true );
//! assert_eq!( a.gcd( &(300u16.into() )) , 100u8.into() );
//! assert_eq!( a.lcm( &(440u16.into() )) , 4400u16.into() );
//! # }
//! ```
//!
//! A third parameter, `Nct` (default) or `Ct`, selects constant-time bodies.
//! `Ct` leaves out operations that can only be written with data-dependent
//! control flow, such as division, `ilog`, `isqrt` and string parsing, so
//! using them is a compile error. On targets without a conditional-select
//! instruction (Cortex-M0, AVR, and `u64` limbs on 32-bit RISC-V), some
//! operations are not covered by the constant-time checks. On AVR,
//! `FixedUInt` with `u8` limbs can branch on the final carry in
//! `CiosRowOps::mul_acc_shift_row` at opt-level `"s"`.

/// Fixed-size big integer implementation
pub mod fixeduint;

/// Machine word and doubleword
mod machineword;

/// Fixed-capacity, runtime-length unsigned bignum. See the module header.
pub mod heapless;

pub use crate::fixeduint::{FixedUInt, NonZeroFixedUInt};
pub use crate::machineword::MachineWord;

pub use crate::heapless::{HeaplessBigInt, NonZeroHeaplessBigInt};
