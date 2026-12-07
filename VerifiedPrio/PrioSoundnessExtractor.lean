import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
Prio aggregates one boolean input per client. A SNIP check forces each
submitted value through the polynomial `x * (x - 1)`. Without that check a
single client can add an arbitrary integer to the published sum. With the
check every accepted input lies in `{0, 1}`, so the aggregate is at most the
number of clients. A nonzero Schwartz–Zippel defect is cancelled by at most
one challenge.
-/

namespace VerifiedPrio.PrioSoundnessExtractor

/-- A boolean SNIP root on `ℤ` is exactly `0` or `1`. -/
theorem int_snip_zero_or_one (x : ℤ) (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases Int.mul_eq_zero.mp h with hx | hx
  · exact Or.inl hx
  · exact Or.inr (by omega)

/-- Each root of the boolean SNIP polynomial lies in the unit interval. -/
theorem int_snip_unit_bounds (x : ℤ) (h : x * (x - 1) = 0) : 0 ≤ x ∧ x ≤ 1 := by
  rcases int_snip_zero_or_one x h with rfl | rfl
  · decide
  · decide

/--
999 honest clients contribute `0`. One rogue client opens unchecked shares
`(500000, 500000)` of `1000000`. The published sum is `1000000`, which is
strictly larger than the largest sum `1000` boolean clients can produce.
-/
theorem unchecked_single_rogue_client_poisons_sum :
    let honClients : ℕ := 999
    let honSum : ℤ := 0
    let rogueShares : ℤ × ℤ := (500000, 500000)
    let rogueInput : ℤ := 1000000
    let maxValidSum : ℤ := 1000
    honClients = 999 ∧
      honSum = 0 ∧
      rogueShares.1 + rogueShares.2 = rogueInput ∧
      honSum + (rogueShares.1 + rogueShares.2) = 1000000 ∧
      1000000 > maxValidSum := by
  decide

/-- The input `1000000` fails the SNIP boolean check. -/
theorem rogue_input_rejected_by_snip_check :
    (1000000 : ℤ) * (1000000 - 1) ≠ 0 := by
  decide

/--
Every client in `S` that passes `x * (x - 1) = 0` contributes `0` or `1`.
The aggregate is therefore nonnegative and at most `|S|`.
-/
theorem snip_verified_clients_bounded_aggregate
    {ι : Type*} (S : Finset ι) (x : ι → ℤ)
    (hsnip : ∀ i ∈ S, x i * (x i - 1) = 0) :
    0 ≤ S.sum x ∧ S.sum x ≤ S.card := by
  have hunit : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1 :=
    fun i hi => int_snip_unit_bounds (x i) (hsnip i hi)
  refine ⟨Finset.sum_nonneg fun i hi => (hunit i hi).1, ?_⟩
  have hle : ∀ i ∈ S, x i ≤ 1 := fun i hi => (hunit i hi).2
  have hsum : S.sum x ≤ S.card • (1 : ℤ) := Finset.sum_le_card_nsmul S x 1 hle
  have hcard : S.card • (1 : ℤ) = S.card := by simp
  exact le_of_le_of_eq hsum hcard

/--
A nonzero defect polynomial `r ↦ r * defect` takes each value at most once.
Equal evaluations at two challenges force those challenges to coincide.
-/
theorem schwartz_zippel_nonzero_defect_pins_at_most_one_challenge
    (defect r1 r2 : ℤ) (hdef : defect ≠ 0) (h : r1 * defect = r2 * defect) :
    r1 = r2 :=
  Int.eq_of_mul_eq_mul_right hdef h

end VerifiedPrio.PrioSoundnessExtractor
