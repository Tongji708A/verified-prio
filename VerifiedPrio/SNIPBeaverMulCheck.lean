import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Prio's secret-shared non-interactive proof (SNIP) uses a Beaver triple to
check a multiplication without revealing the inputs.

A Beaver triple satisfies `c = a * b`. The parties open the masked values
`d = x - a` and `e = y - b`. Reconstructing

`d * e + e * a + d * b + c`

yields `x * y`. In the two-server split, the public product `d * e` is added
on server 0 only; adding it on both servers overcounts by exactly `d * e`.

A boolean wire is checked by the degree-2 polynomial `x * (x - 1)`, which
vanishes if and only if `x ∈ {0, 1}`.
-/

namespace VerifiedPrio.SNIPBeaverMulCheck

variable {R : Type*} [CommRing R]

/-- Server 0's share of the Beaver product. This share carries `d * e`. -/
def beaverShare0 (d e a0 b0 c0 : R) : R :=
  d * e + e * a0 + d * b0 + c0

/-- Server 1's share of the Beaver product. This share omits `d * e`. -/
def beaverShare1 (d e a1 b1 c1 : R) : R :=
  e * a1 + d * b1 + c1

/-- Adding the two server shares recovers `x * y` from a valid Beaver triple. -/
theorem beaver_two_server_exact_product
    (x y a b d e a0 a1 b0 b1 c0 c1 : R)
    (ha : a0 + a1 = a) (hb : b0 + b1 = b) (hc : c0 + c1 = a * b)
    (hd : d = x - a) (he : e = y - b) :
    beaverShare0 d e a0 b0 c0 + beaverShare1 d e a1 b1 c1 = x * y := by
  unfold beaverShare0 beaverShare1
  subst_vars
  have hprod : c0 + c1 = (a0 + a1) * (b0 + b1) := hc
  calc
    (x - (a0 + a1)) * (y - (b0 + b1)) + (y - (b0 + b1)) * a0 + (x - (a0 + a1)) * b0 + c0 +
        ((y - (b0 + b1)) * a1 + (x - (a0 + a1)) * b1 + c1) =
      (x - (a0 + a1)) * (y - (b0 + b1)) + (y - (b0 + b1)) * (a0 + a1) +
        (x - (a0 + a1)) * (b0 + b1) + (c0 + c1) := by ring
    _ = (x - (a0 + a1)) * (y - (b0 + b1)) + (y - (b0 + b1)) * (a0 + a1) +
        (x - (a0 + a1)) * (b0 + b1) + (a0 + a1) * (b0 + b1) := by rw [hprod]
    _ = x * y := by ring

/-- If both servers add `d * e`, the reconstructed product is too large by `d * e`. -/
theorem buggy_both_servers_adding_de_overcounts
    (d e a0 b0 c0 a1 b1 c1 : R) :
    (d * e + e * a0 + d * b0 + c0) + (d * e + e * a1 + d * b1 + c1) -
        (beaverShare0 d e a0 b0 c0 + beaverShare1 d e a1 b1 c1) = d * e := by
  unfold beaverShare0 beaverShare1
  ring

/-- The SNIP boolean polynomial vanishes exactly on `{0, 1}`. -/
theorem boolean_snip_polynomial_iff (x : ℤ) :
    x * (x - 1) = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · omega
    · omega
  · rintro (rfl | rfl) <;> decide

/-- A root of the boolean polynomial lies in the unit interval. -/
theorem boolean_snip_bounds_zero_one (x : ℤ) (h : x * (x - 1) = 0) :
    0 ≤ x ∧ x ≤ 1 := by
  rcases (boolean_snip_polynomial_iff x).mp h with rfl | rfl
  · decide
  · decide

/-- Both valid boolean wire values satisfy the SNIP check. -/
theorem valid_zero_one_annihilates_snip :
    (0 : ℤ) * (0 - 1) = 0 ∧ (1 : ℤ) * (1 - 1) = 0 := by
  decide

end VerifiedPrio.SNIPBeaverMulCheck
