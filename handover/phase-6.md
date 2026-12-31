# Handover — Phase 6 (§7 Māyā & Liberation) — LANDED

**Date:** 2027-01-01. **Status:** `lake build` green, zero warnings, `sorry`-free,
Mathlib-free, committed. **Scope reopened** (Robin) past the §6 summit: the target
is now the §9 jewel (formal *neti-neti*). Path is forced: §7 ✓ → §8 → §9.

## 1. What was formalised — `Vedanta/Maya/Liberation.lean`

The epistemic representation of Māyā (illusion) and Mokṣa (liberation), under the
standing §6 assumption that reality is non-dual.

- **Extended ontology** `EOnto` (Eq 108) = §5's `Onto` + a possible true-Self
  `h : 𝒳 → 𝒳`. **Extended language** `EFormula` (Eq 107) = §5's `Formula` + the
  atom `salf a x` (`α(a)=x`, Eq 110). Semantics `evalu` (Prop-valued).
- **The three finite-conjunction formulas**, built by explicit list-recursion with
  one unfolding lemma apiece (collapsing syntax → the `EOnto.Indep` predicate):
  `Jf` (Eq 106, `evalu_Jf`), `Ubf` (Eq 112, `evalu_Ubf`), `Uabf` (Eq 113,
  `evalu_Uabf`).
- **`MayaModel`** = `SelfModel` + `elems`/`complete` (finiteness, F6.1) + the §5
  possibility layer re-stated over `EOnto` (`poss`, `poss_ne`, `ax_reliable`,
  `ax_incl`). Extended `K`, plus the two `K`-facts §7 needs re-proved here:
  `incl` (Eq 76) and `consistent` (Prop 8(2)); also `preservation` (Prop 8(3)).
- **Def 30–33**: `MP` (projection), `MC` (concealment), `MS` (erroneous
  self-id), `Maya` (their disjunction).
- **Prop 10**: `MP_imp_MC`, `MS_imp_MC` — projection and superimposition each
  force concealment.
- **Theorem 10** `maya_iff_concealment` — Māyā ⟺ concealment (the collapse; needs
  `propext` only). **Cor 9** `maya_iff_exists`.
- **Def 34/35 + Theorem 11** `lib_iff_realization` — liberation ⟺ direct
  realisation of `Uₐ,ᵦ`. **Prop 11** necessity `lib_imp_accept`.
- **Eq 114** `eq114_actual` — `Uₐ,ᵦ` true in reality (the only §7 result using
  Ax7–9, via Thm 7/8).

## 2. The load-bearing finding (reusable in §8–§9)

Tracing the proofs showed the **positive line of §7 never uses the upādhi axioms**
(Ax7–9). It turns on the syntactic shape of `Uₐ,ᵦ`, on `a ≠ b` (empirical rank
`< n = ρ(b)`, lemma `emp_ne_brahman`), and on the epistemic axioms. So `MayaModel`
has no non-duality fields; Ax7–9 are parameters of `eq114_actual` alone. This kept
the structure minimal and is the §5/§6 "hypotheses-not-fields" discipline (F5.1)
carried forward. **For §8**: the same minimality should hold — revision is about
the *epistemic* state, so a `RevisionModel` likely extends `MayaModel` with a
revision operation and needs Ax7–9 only where a theorem asserts something true *in
reality*.

## 3. Bare-core facts banked (new this phase)

- **Finiteness = `List 𝒳` + `∀ x, x ∈ elems`** (F6.1). No `Fintype`/`Finset` in
  core. Big conjunction `⋀_{y∈𝒳}` = fold over `elems`; `complete` turns
  `∀ y ∈ elems` into `∀ y`. **§8–§9 will reuse `M.elems`/`M.complete`** — §9's
  invariance argument in particular wants to quantify over all atoms, which is a
  fold over `elems`.
- **Zero-warning `if`**: `if_pos`/`if_neg` are **deprecated** in toolchain v4.37.1
  (they build but warn — fails our zero-warning bar). Drive an `if` in a proof
  with the `split` tactic + `next h => …`; it is core and silent. `split_ifs` is
  still Mathlib-only.
- **Empty list membership**: `List.not_mem_nil` changed signature; use `nomatch hy`
  (or `cases hy`) to discharge `y ∈ [] → _`.
- **`List.mem_cons`** (`a ∈ b::l ↔ a = b ∨ a ∈ l`) is in core and is the workhorse
  for the fold-unfolding lemmas.
- **Custom list-recursion + "unfolding lemma" pattern** works cleanly: define the
  fold by explicit recursion (not `List.foldl`), prove `evalu … ↔ seed ∧ ∀ y ∈ ys,
  …` by `induction ys … | cons … => rw [def, ih]; …`, generalising the `acc`
  (seed) argument by introducing it *after* the induction. See `evalu_negDAll` /
  `evalu_negJExcept`.
- Axioms used: the standard classical trio (`propext, Classical.choice,
  Quot.sound`), same baseline as §6. `Classical.em` for the two double-negations
  (Cor 9, Thm 11). No `by_contra`/`∃!` (still absent — Phase 2/5).

## 4. Scope cut — witness-model results (F6.5)

Not built: Prop 11 *non*-sufficiency (Eq 129), §7.5 Prop 12 + Cor 10 (Māyā is
epistemic not ontological), Examples 18–19. All need a concrete `MayaModel` witness
with explicit `𝒫_ℓ(s) = {ω_*, ω'}` — equality of the arbitrary function-type
`f`/`d`/`h` components of an `EOnto`, the same counterexample cost scoped out in
§5 (Prop 7) and §6 (Example 16). Bounded, self-contained addition if wanted. The
positive characterisations — the section's actual theorems — are complete.

## 5. Next — Phase 7 (§8 Revision & Attainability)

Read §8 of the PDF in full first (plan §6 statements are provisional). Expected:
- **§8.1** epistemic revision rule & sublation — an operation on epistemic states
  (shrinking/updating the possibility sets `𝒫_ℓ(s)`).
- **Thm 12** preservation of established knowledge under revision.
- **Thm 13** stability of liberation under *truthful* revisions — the headline;
  liberation, once attained, is not lost. Builds directly on `lib_iff_realization`.
- **Thm 14** nec&suff for attainability in finite models (uses `elems`/`complete`).
- **Thm 15** min number of revisions = minimum set cover. **Check whether the
  set-cover structure is forced by the content or a cute encoding** (risk register)
  and record the verdict in `FAITHFULNESS.md`. May need a bespoke minimum-set-cover
  definition in bare core (no Mathlib) — consider a spike.

File: `Vedanta/Revision/Stability.lean`. Extend `MayaModel` (keep Ax7–9 as
parameters). Then §9 is the jewel: the inexpressibility metatheorem, contrasting
the restricted language `ℒ_{ρ,D}` (= §5's `Formula`, embeddable into `EFormula`
by dropping `salf`) against `ℒ_{ρ,D,α}` — budget it its own spike.

**The carob grows.** Six phases, one handover chain. From the axioms: Brahman is
unique, Ātman = Brahman, and now — *Māyā is concealment, liberation is realising
what already holds.* Two sections from the jewel.
