import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
Additive secret sharing for Prio-style aggregation
(Corrigan-Gibbs & Boneh, NSDI 2017).

Each client `i` splits a value into one additive share per server. Servers
never see a client's input; they sum the shares they hold. Because finite
sums of an additive commutative monoid commute, the sum of server-local
aggregates equals the sum of client values whenever each client's shares
reconstruct that value.
-/

namespace VerifiedPrio.AdditiveShareAggregation

variable {α β : Type*}

/-- Swapping the client and server summations does not change the total. -/
theorem server_local_sums_equal_global_client_sum
    {M : Type*} [AddCommMonoid M]
    (Clients : Finset α) (Servers : Finset β) (share : α → β → M) :
    Clients.sum (fun i => Servers.sum (fun j => share i j)) =
      Servers.sum (fun j => Clients.sum (fun i => share i j)) :=
  Finset.sum_comm

/-- If every client's shares sum to its true input, the servers' local sums
recover the aggregate `Clients.sum x`. -/
theorem valid_shares_recover_true_aggregate
    (Clients : Finset α) (Servers : Finset β) (share : α → β → ℤ) (x : α → ℤ)
    (h : ∀ i ∈ Clients, Servers.sum (fun j => share i j) = x i) :
    Servers.sum (fun j => Clients.sum (fun i => share i j)) = Clients.sum x := by
  rw [← Finset.sum_comm]
  exact Finset.sum_congr rfl h

/-- Two-server split: client sends `x - r` to one server and mask `r` to the other. -/
theorem two_server_share_split (x r : ℤ) : (x - r) + r = (x : ℤ) := by
  ring

/-- Three-server split: two independent masks, with the residual on the remaining server. -/
theorem three_server_share_split (x r1 r2 : ℤ) : (x - r1 - r2) + r1 + r2 = (x : ℤ) := by
  ring

/-- Affine statistic `a · input + b`. Only the first server adds the intercept `b`;
the second contributes the scaled share alone. -/
theorem affine_statistic_from_shares (a b s1 s2 : ℤ) :
    (a * s1 + b) + a * s2 = a * (s1 + s2) + (b : ℤ) := by
  ring

end VerifiedPrio.AdditiveShareAggregation
