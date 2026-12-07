# Verified Prio Private Aggregate Statistics & SNIP Proofs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-prio/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-prio/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Prio: Private, Robust, and Scalable Computation of Aggregate Statistics* by Henry Corrigan-Gibbs and Dan Boneh (14th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2017, pp. 259–282 / [IACR ePrint 2017/188](https://eprint.iacr.org/2017/188)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Prio** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Commuting Share & Client Sums (`AdditiveShareAggregation.lean`)**: Proves `∑_{i ∈ Clients} ∑_{j ∈ Servers} share(i, j) = ∑_{j ∈ Servers} ∑_{i ∈ Clients} share(i, j)`, letting each server sum locally in `O(N)` before a single final `O(1)` sum release!
- **SNIP Beaver Multiplication Identity (`SNIPBeaverMulCheck.lean`)**: Proves that for any valid Beaver triple `c = a * b` with public openings `d = x - a, e = y - b`, `d * e + e * a + d * b + c = x * y` holds identically over `[CommRing R]`, enabling 1-round linear share verification of `x * (x - 1) = 0`!
- **`1`-of-`s` Server Privacy (`OneHonestServerPrivacy.lean`)**: Proves exact uniform bijection for the honest server's share `[x]_{j*} = x - ∑_{j ≠ j*} [x]_j`.
- **Unvalidated-Share Poisoning Attack & SNIP Range Defense (`PrioSoundnessExtractor.lean`)**: Exhibits how a single rogue client submitting additive shares of `x_bad = 1,000,000` corrupts a `1,000`-user poll average without SNIP validation, and proves `0 ≤ ∑_{i=1}^N x_i ≤ N` when every client passes `x_i * (x_i - 1) = 0` over `ℤ`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Multi-server additive secret sharing `∑_{j=1}^s [x_i]_j = x_i` commuting with `N`-client statistical summation | `server_local_sums_equal_global_client_sum`, `valid_shares_recover_true_aggregate`, `two_server_share_split`, `three_server_share_split`, `affine_statistic_from_shares` | [`AdditiveShareAggregation.lean`](VerifiedPrio/AdditiveShareAggregation.lean) |
| Secret-Shared Non-Interactive Proof (`SNIP`) Beaver-triple linear identity `(d · e + e · [a] + d · [b] + [c]) - [z] = 0` verifying `x · (x - 1) = 0` | `beaver_two_server_exact_product`, `buggy_both_servers_adding_de_overcounts`, `boolean_snip_polynomial_iff`, `boolean_snip_bounds_zero_one`, `valid_zero_one_annihilates_snip` | [`SNIPBeaverMulCheck.lean`](VerifiedPrio/SNIPBeaverMulCheck.lean) |
| `(s - 1)`-server collusion privacy bijection hiding individual client input `x_i` whenever at least `1` Prio server is honest | `honest_share_completes_any_secret`, `honest_share_bijection_for_fixed_corrupt_view`, `beaver_mask_d_hides_x`, `at_least_one_honest_server`, `all_s_corrupt_recovers_secret` | [`OneHonestServerPrivacy.lean`](VerifiedPrio/OneHonestServerPrivacy.lean) |
| Single malicious client poisoning aggregate sum (`x_bad = 10^9`) when SNIP boolean check `x · (x - 1) = 0` is omitted, plus bounded aggregate range | `int_snip_zero_or_one`, `int_snip_unit_bounds`, `unchecked_single_rogue_client_poisons_sum`, `rogue_input_rejected_by_snip_check`, `snip_verified_clients_bounded_aggregate`, `schwartz_zippel_nonzero_defect_pins_at_most_one_challenge` | [`PrioSoundnessExtractor.lean`](VerifiedPrio/PrioSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Catastrophic Aggregate Distortion From One Unchecked Additive Share ([`PrioSoundnessExtractor.lean`](VerifiedPrio/PrioSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Pure additive secret sharing hides `x_i` perfectly from `s - 1` servers, so servers cannot inspect `[x_i]_j` directly to spot `x_i = 10^9 ∉ {0, 1}`; omitting SNIP validation lets **one** malicious client shift the global sum arbitrarily!
   - **Our Solution**: We formalize both the single-client arbitrary sum-shift counterexample and prove `x * (x - 1) = 0 → (0 ≤ x ∧ x ≤ 1)` over `ℤ` bounding `N`-client sums strictly inside `[0, N]`.
2. **Quadratic Term Cancellation Failure If `d * e` Public Constant Is Added on Every Server ([`SNIPBeaverMulCheck.lean`](VerifiedPrio/SNIPBeaverMulCheck.lean))**:
   - **Open Problem During Verification**: In Beaver reconstruction of `x * y = d * e + e * a + d * b + c`, `[a], [b], [c]` are additive shares summed across `s` servers, whereas `d * e` is a **public** constant—if all `s` servers add `d * e`, the sum produces `s * (d * e)` instead of `1 * (d * e)`!
   - **Our Solution**: We formalize this exact `(s - 1) * d * e` multi-server overcounting pitfall and prove exact reconstruction when only Server `0` adds `d * e`!

## Scope

This repository mechanizes commuting share/client sums, SNIP Beaver-triple multiplication checks (including Server-0 public-constant placement), `(s-1)`-server privacy, and `{0, 1}` aggregate bounds of Prio.

## Axiom Audit

[`VerifiedPrio/Audit/Axioms.lean`](VerifiedPrio/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPrio/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_prio,
  author       = {Xu, Hao},
  title        = {{Verified Prio}: A {Lean~4} Formalization of Additive Secret-Shared Aggregation, Secret-Shared Non-Interactive Proofs (SNIPs), $1$-of-$s$ Honest Server Privacy, and Malicious-Client Range Poisoning Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-prio}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Prio: Private, Robust, and Scalable Computation of Aggregate Statistics* by Henry Corrigan-Gibbs and Dan Boneh (14th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2017, pp. 259–282 / [IACR ePrint 2017/188](https://eprint.iacr.org/2017/188)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
