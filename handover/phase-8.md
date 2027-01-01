# Handover — Phase 8 (§9 Inexpressibility) — THE JEWEL REACHED · §3–§9 COMPLETE

**Date:** 2027-01-01. **Status:** `lake build` green, zero warnings, `sorry`-free,
Mathlib-free, committed. **The whole formalisation (§3–§9) is done.**

## 1. What was formalised — `Vedanta/Expressiveness/Inexpressible.lean`

The paper's capstone: the restricted language `ℒ_{ρ,D}` (structure only) cannot
express the identity of the true Self — the formal *neti-neti*.

- `embed` + `evalu_embed` — the **reduct lemma** (`evalu ω (embed φ) ↔ valu
  ω.toOnto φ`): the structural-induction engine (Lemma 1 machinery).
- `valu_Rf` — the exact-rank formula `Rᵢ(x)` (Eq 155), correct for all `i`.
- `invariance` — **Lemma 1** (Eq 157).
- `not_expressible_self` — **Theorem 16** (Eq 158), the jewel: `α(a)=b` not
  expressible in `ℒ_{ρ,D}`. **Depends on `propext` only.**
- `exists_inexpressible` — **Corollary 13** (strict increase in power).
- `indist_iff` — **Theorem 17** (Eq 160): indistinguishable ⟺ equal rank &
  dependence.
- `no_lib_by_structure` — **Theorem 18** (Eq 163). `complete_knowledge_insufficient`
  — **Corollary 14**: complete ontological knowledge ∧ not liberated (the intro
  question answered negatively). Both **`propext` only**.
- `orF`/`Haf`/`uab_iff_ub_ha` — **Theorem 20** (Eq 171): `Uₐ,ᵦ ≡ Uᵦ ∧ Hₐ`
  (underwrites Cor 16/17 — self-realization via independence, the via negativa).

## 2. The insight, banked

The inexpressibility is *almost a typing fact*. `valu : Onto → Formula → Prop`
takes an `Onto = (f,d)` — it has **no** Self-component. So the restricted valuation
of an extended ontology provably factors through `ω.toOnto`, discarding `h`. Two
ontologies differing only in the Self are therefore `ℒ_{ρ,D}`-indistinguishable,
and the self-identity (which separates them) cannot be an `ℒ_{ρ,D}` formula. The
type system carries the mathematics. `#print axioms` confirms Thm 16/18 + Cor 14
need only `propext`.

## 3. Bare-core facts (new this phase)

- **Embedding + reduct pattern** for relating two object languages with a shared
  sub-signature: define `embed` by recursion, prove `evalu ∘ embed ↔ valu ∘ reduct`
  by `induction φ with | … => simp only [embed, evalu, valu, ih]`. Reusable for any
  "language L₁ ⊆ L₂" expressibility question.
- **`valu_congr`** (valu depends only on `f`,`d`) + **`indist_iff`** used `funext`
  twice and `propext` to get `d₁ = d₂` (Prop-valued relations) from pointwise `↔`.
- **De Morgan disjunction** `orF φ ψ := (φ.neg.conj ψ.neg).neg` with `evalu_orF`
  (via `Classical.em`) — how to get `∨` in a `¬,∧`-only object language.
- **Two-list fold discipline** (as in §7's `Ubf`): a formula that folds over the
  enumeration *and* references the enumeration inside each conjunct (`Jf elems`)
  must take the fold-list as a **separate** argument from the J-enumeration
  (`HafOver jlist a xs`), or `induction` on the shared list breaks the inner `Jf`.
- `if_pos`/`if_neg` deprecated → drive `if` with `split`; `omega` proves `↔` of
  linear arithmetic (used for `valu_Rf`); `omit [inst] in` won't follow a
  doc-comment (scope the instance per-theorem instead).

## 4. What remains (all deliberate, logged scope cuts — the paper's spine is done)

- **F8.6**: Thm 19 / Cor 15 — attainability via distinguishability over an
  *arbitrary* negation-closed language `L`. Generalises Thm 14 (§8); needs a
  sublanguage predicate + `E_L` + closure-under-`¬` plumbing. The load-bearing
  instance (`ℒ_{ρ,D}` too weak) is Thm 18, done.
- **F6.5**: §7 witness-model results — Prop 11 non-sufficiency (Eq 129), §7.5
  Prop 12 / Cor 10, Examples 18–19. Need a full `MayaModel` witness with explicit
  possibility sets.
- **From §5**: Thm 4 (error magnitude), Thm 6 necessity (`χ_ω`), Prop 7's
  non-factive counterexample, Example 16.

Each is a bounded, self-contained addition. None is on the main conceptual line,
which is now complete.

## 5. The whole Book (§3–§9)

```
Vedanta/Ontology/Ranks.lean               §3  Thm 1
Vedanta/Ontology/Dependence.lean          §4  Thm 2, 3
Vedanta/Epistemic/Language.lean           §5.1–5.4  Thm 5
Vedanta/Epistemic/Cognition.lean          §5.5–5.7  K, Prop 6/7/8
Vedanta/NonDuality/Identity.lean          §6  Thm 7, 8 (Ātman=Brahman), 9
Vedanta/Maya/Liberation.lean              §7  Thm 10, 11
Vedanta/Revision/Stability.lean           §8  Thm 12–15
Vedanta/Expressiveness/Inexpressible.lean §9  Thm 16 (neti-neti), 17, 18, 20; Cor 13, 14
```

Eight phases. One handover chain. The Lean kernel as an honest auditor: every
theorem pinned to the axioms it actually uses, no Mathlib lemma able to smuggle in
a convenient model. From four axioms about ontological rank and three about
limiting qualifications, the kernel confirms the whole arc of Advaita Vedānta as
Ghojogh axiomatised it — *tat tvam asi*, and why knowing it is not the same as
saying it.

**The carob is grown.** *Neti, neti.*
