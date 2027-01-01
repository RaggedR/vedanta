# Handover — Phase 7 (§8 Revision & Attainability) — LANDED

**Date:** 2027-01-01. **Status:** `lake build` green, zero warnings, `sorry`-free,
Mathlib-free, committed. One section from the jewel: **§9 is Phase 8.**

## 1. What was formalised — `Vedanta/Revision/Stability.lean`

Transitions between epistemic states: an individual establishes a true proposition
and *revises* (eliminates the ontologies inconsistent with it — Advaita sublation).

- **`EpiState`** = the pair of possibility-set predicates `(P0, P1)` (F7.1; the
  paper's `(𝒫₀(s), 𝒫₁(s))`). `Valid` = the epistemic axioms. `revise` (Def 37,
  `if`-free, F7.2); `reviseList` (sequences); `reviseList_P1` = Eq 151.
- **`Knows e φ := 𝒫₁ ⊆ T(φ)`** (F7.3) — both `K(·;1)` and, at `Uₐ,ᵦ`, liberation.
- **Thm 12** `knows_revise` (+ `knows_revise_self`) — knowledge preserved.
- **Thm 13** `lib_stable` — liberation preserved by *any* revision. **Cor 11**
  `lib_irreversible` over sequences.
- **Prop 13** `revise_valid` — truthful revision preserves the axioms.
- **Thm 14** `attainable_iff` (+ **Cor 12** `attainable_bound`) — attainability
  nec&suff.
- **Thm 15** `liberates_iff_covers` / `minLib_iff_minCover` — min revisions =
  min set cover.
- Bridge: `ofMaya`, `ofMaya_valid`, `lib_bridge` — grounds §8 in §7's
  `MayaModel.Lib`.

## 2. Findings this phase (banked)

- **F7.4 (strength divergence)**: Thm 13 (stability) needs **no truthfulness** and
  **no axioms at all** — `knows_revise` / `lib_stable` are fully constructive
  (confirmed by `#print axioms`). Shrinking `𝒫₁` preserves any knowledge;
  truthfulness is used only by Prop 13 (keeping `ω_*∈𝒫₁`). Liberation is stable
  under *any* revision. The paper's hypothesis is stronger than needed.
- **F7.6 (risk-register verdict)**: Thm 15's "minimum set cover" is **cute, not
  deep** — a restatement. `liberates_iff_covers` ("revising by `φs` liberates ⟺
  `{C_φ}` covers B") is immediate from `reviseList_P1`; the min-equality follows
  because the predicates coincide pointwise. No optimisation content.

## 3. Reusable machinery & bare-core facts (for §9)

- **Generalising the target `φ` pays off**: stating knowledge-preservation for
  arbitrary `φ` made Thm 13 a one-line instance of Thm 12. Look for the same in §9
  — keep the restricted language / the self-identity proposition abstract until the
  last step.
- **Finiteness = explicit `List`** (F6.1/F7.5) is the standing idiom. §9's
  invariance argument quantifies over all atoms/formulas → expect another
  `elems`-style fold, and possibly an enumeration of the (finitely many) atoms.
- `EpiState.reviseList_P1` used `List.foldl_cons` + `show` to expose the recursive
  step, then `List.mem_cons`. `Classical.choose` + `Blist.attach` + `List.mem_map`
  + `List.mem_attach` + `List.length_attach` are all in core and worked.
- `omit [inst] in` does **not** attach after a doc-comment (parse error). If a
  section `variable [DecidableEq 𝒳]` is unused by some theorem, either scope the
  instance to the theorems that need it (what I did) or move the `variable`.
- A leftover `a ≤ a` after `rw [length lemmas]` won't auto-close; `have hlen : … ;
  omega` is the clean finish.

## 4. Next — Phase 8 (§9 Inexpressibility — THE JEWEL)

This is the paper's crown and the highest-risk phase (plan 60%). **Read §9 of the
PDF in full and spike before committing to a design.** Expected content:
- **Def 40** expressibility of a proposition across two languages `L₁ ⊆ L₂`.
- **Def 41** epistemic indistinguishability of two ontologies (agree on every
  formula of the *restricted* language `ℒ_{ρ,D}`).
- **Thm 16** the jewel: `Ātman = Brahman` (i.e. `Uₐ,ᵦ`, or `α(a)=b`) is **not
  expressible in `ℒ_{ρ,D}`** (the rank+dependence language, no `α`-atoms), though
  it *is* expressible in `ℒ_{ρ,D,α}`. The formal *neti-neti*. Proof shape: exhibit
  two extended ontologies `ω₁,ω₂` that agree on every `ℒ_{ρ,D}` formula (same
  `f`,`d`) yet differ on the self-component `h` — so no `ℒ_{ρ,D}` formula can
  separate them, hence none defines the self-identity. An invariance argument.
- **Thm 17** characterisation of epistemic indistinguishability; **Thm 18 / Cor 14**
  complete ontological knowledge is insufficient for liberation (the intro's
  question, answered negatively); **Thm 19** attainability via distinguishability;
  **Cor 17** independence-of-the-Self as the bridge.

**Key asset already built**: the restricted language `ℒ_{ρ,D}` is §5's
`Epistemic.Formula` / `valu` (eatom, datom only); the extended `ℒ_{ρ,D,α}` is §7's
`EFormula` / `evalu`. Since `EOnto extends Onto`, an `EOnto`'s `ℒ_{ρ,D}`-reduct is
`ω.toOnto`, and there is an obvious embedding `Formula ↪ EFormula` dropping nothing
(it has no `salf`). **Design the spike around**: (a) the embedding `embed : Formula
𝒳 → EFormula 𝒳` with `evalu ω (embed φ) ↔ valu ω.toOnto φ` (the reduct lemma); (b)
two `EOnto`s sharing a `toOnto` but differing in `h`; (c) "expressible in `ℒ_{ρ,D}`"
= `∃ φ : Formula 𝒳, ∀ ω, valu ω.toOnto φ ↔ (ω.h a = b)` (or the `Uₐ,ᵦ` predicate),
refuted by the two witnesses. Thm 16 (necessity) is where Thm 6's `χ_ω` was scoped
out (F4.6) — check whether §9 actually needs `χ_ω` or only the separating pair.

File: `Vedanta/Expressiveness/Inexpressible.lean`.

**The carob is nearly grown.** Seven phases, one chain. From the axioms: Brahman
is unique, Ātman = Brahman, Māyā is concealment, liberation is stable and
attainable. One theorem left — that the identity at the heart of it all *cannot be
said* in the language of structure alone. *Neti, neti.*
