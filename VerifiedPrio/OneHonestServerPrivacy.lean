import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
Prio `(s - 1)`-server collusion privacy
(Corrigan-Gibbs & Boneh, NSDI 2017).

Over an additive commutative group, any coalition of `s - 1` servers holds a
sum `corruptSum`. For every candidate client secret `x`, there is a unique
honest share `x - corruptSum` that completes the secret. The same cancellation
is the Beaver mask: a public difference `d = x - a` does not determine `x`.
Privacy needs at least one honest server. If both shares of a two-server split
are leaked, their sum is the secret.
-/

namespace VerifiedPrio.OneHonestServerPrivacy

variable {G : Type*} [AddCommGroup G]

/-- Honest server share that completes `x` given the corrupt servers' sum. -/
def honestShare (x corruptSum : G) : G :=
  x - corruptSum

/-- Any candidate secret is recovered by adding the honest share to the corrupt sum. -/
theorem honest_share_completes_any_secret (x corruptSum : G) :
    honestShare x corruptSum + corruptSum = x := by
  unfold honestShare
  abel

/-- For a fixed secret the corrupt sum is determined by the honest share, and
for a fixed corrupt sum the secret is determined by the honest share. -/
theorem honest_share_bijection_for_fixed_corrupt_view
    (x corruptSum1 corruptSum2 corruptSum x1 x2 : G) :
    (x - corruptSum1 = x - corruptSum2 ↔ corruptSum1 = corruptSum2) ∧
      (x1 - corruptSum = x2 - corruptSum ↔ x1 = x2) := by
  constructor
  · constructor
    · intro h
      exact sub_right_inj.mp h
    · intro h
      exact sub_right_inj.mpr h
  · constructor
    · intro h
      exact sub_left_inj.mp h
    · intro h
      exact sub_left_inj.mpr h

/-- A Beaver mask `a` hides `x` behind `d = x - a`. For a fixed public `d`,
each candidate secret `x'` has a unique mask `a' = x' - d`. -/
theorem beaver_mask_d_hides_x (x a d x' : G) :
    (x - a) + a = x ∧ ∃! a' : G, x' - a' = d := by
  constructor
  · abel
  · refine ⟨x' - d, ?_, ?_⟩
    · abel
    · intro a' ha'
      apply sub_right_inj.mp
      calc
        x' - a' = d := ha'
        _ = x' - (x' - d) := by abel

/-- Fewer than `s` corrupt servers leaves at least one honest server. -/
theorem at_least_one_honest_server {s corrupt : Nat} (h : corrupt < s) :
    1 ≤ s - corrupt := by
  omega

/-- When both shares of a two-server split are leaked and the second is the
residual `x - s0`, the coalition reconstructs the client secret. -/
theorem all_s_corrupt_recovers_secret (x s0 s1 : G) (hs1 : s1 = x - s0) :
    s0 + s1 = x := by
  rw [hs1]
  abel

end VerifiedPrio.OneHonestServerPrivacy
