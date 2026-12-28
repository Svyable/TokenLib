# TRILOCK semantic token — unverified held source

Base 03b0b5bc66cbd5f4778990d56c2e8881309eaafc. Lean 4.36.0 bundled Std and core integer `omega` tactic; no Mathlib or third-party dependency. TRILOCK is a proposed TokenLib semantic word, **not a tokenizer ID** and not a claim of novel underlying mathematics.

`SemanticToken Context` carries a key, typed meaning, executable Boolean checker and exact checker specification. `TripleContext` requires three distinct objects, supplied coalition values and target. TRILOCK is the property that the full coalition reaches the target while every proper coalition (including empty) falls strictly short. The intended theorem equates the finite checklist with the universal proper-coalition predicate. No assumption about empirical valuation or additive value unless separately stated.

Classical finite Möbius coefficients are separate from target complementarity. Pair weight V(AB)−V(A)−V(B)+V(empty); triple weight V(ABC)−V(AB)−V(AC)−V(BC)+V(A)+V(B)+V(C)−V(empty). Exact reconstruction, difference with identical proper values, and explicit flat-baseline relation to TRILOCK. Arbitrary finite positional inclusion–exclusion recursion, pair/triple specialization, linearity, zero constant nonempty interactions, pure fourth-order example. For finite-set interpretation the input must be duplicate-free and supplied valuation order-independent; no unconditional order-invariance claim is made.

Synthetic examples demonstrate:
- all proper coalition values identical but one full coalition locks a target and one does not;
- monotone values: singles zero, pairs one, triple two, target two gives TRILOCK with negative triple Möbius coefficient −1;
- positive triple interaction despite an already sufficient singleton;
- exact target equality, empty-coalition check, and distinct role condition;
- pure fourth-order coefficient seven.

Independent exact model tests, not proof checks: 393,216 integer valuation/target comparisons (eight values in −1..2, targets −2..3), 2,446 target locks including 283 negative-weight and 294 zero-weight locks; 170,463 positive-weight nonlocks. 700 arbitrary finite positional recursion comparisons (n=0..6) against direct signed subset sums plus additivity, no discrepancies.

**Lean verification pending.** Existing executor has no usable compiler; no cache download, hosted workflow, elaboration, named axiom audit or kernel replay was conducted. 43 named audit pins prepared. Intended local gate `bash checks/verify.sh`: native build, warning-fatal source/tests, importing standard-only audit, two independent target-module replays. Scoped PR/manual workflow has no push trigger. No external PR or main update.

AI-assisted formalization candidate. No novelty, empirical inference or proof claim until exact verification.
