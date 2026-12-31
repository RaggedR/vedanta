import Vedanta.Epistemic.Cognition
import Vedanta.NonDuality.Identity

/-!
# §7 — Mathematical Representation of Māyā and Liberation

Formalises §7 of Ghojogh (arXiv 2612.47808): the epistemic representation of
**Māyā** (illusion) and **Mokṣa** (liberation), under the standing assumption that
the actual ontology is non-dual (§6). Mathlib-free.

**The arc.** §6 proved reality is non-dual: the true Self of every individual *is*
the one Brahman, whether or not they realise it. §7 asks the Advaita question —
*how can one experience duality in a non-dual reality?* — and answers it
epistemically. Three failures of cognition are defined, Māyā is their disjunction,
and liberation is their absence. The payoff is a clean collapse:

- **Theorem 10**: Māyā ⟺ *concealment* alone — the single proposition `Uₐ,ᵦ`
  ("Brahman is the only independent entity, and my true Self is Brahman") failing
  to be *directly realised*.
- **Theorem 11**: liberation ⟺ direct realisation of `Uₐ,ᵦ`. Not *becoming*
  Brahman — *realising* an identity that already holds (Eq 114).
- **Proposition 11**: conceptual acceptance of non-duality is *necessary* for
  liberation — but (paper) not sufficient. This is the intro's question (6).

**The load-bearing observation (traced from the proofs).** Prop 10, Thm 10, Thm 11
and Prop 11's necessity never use the *upādhi* axioms (Ax7–9). They turn on the
*syntactic shape* of `Uₐ,ᵦ` (a finite conjunction pinning b as the unique
independent entity and the Self to b) together with `a ≠ b` (empirical rank is
`< n`, Brahman's is `n`) and the epistemic axioms (inclusion, consistency,
nonemptiness). The non-duality axioms enter only for **Eq 114** — that `Uₐ,ᵦ` is
*true in reality* — which is `eq114_actual`, carrying the Ax7–9 hypotheses exactly
as §6 did. So `MayaModel` stays minimal.

Faithfulness (`FAITHFULNESS.md`):

- **F6.1 Finiteness as an explicit enumeration.** §7.1.1 assumes `𝒳` finite "so
  that statements about all entities are finite conjunctions". Bare Lean core has
  no `Fintype`/`Finset`, so finiteness is `elems : List 𝒳` with
  `complete : ∀ x, x ∈ elems`. The big conjunction `⋀_{y∈𝒳}` is a fold over
  `elems`; completeness turns `∀ y ∈ elems` into `∀ y`.
- **F6.2 Extended ontology `ω = (f, d, h)`** (Eq 108) is `EOnto`, extending §5's
  `Onto` with a *possible true-Self function* `h : 𝒳 → 𝒳`. The actual extended
  ontology `ω_* = (ρ, D, α)` (Eq 109) is `MayaModel.eActual`.
- **F6.3 Extended language `ℒ_{ρ,D,α}`** (Eq 107) is `EFormula`, extending §5's
  `Formula` with the atom `salf a x` for `α(a) = x` (Eq 110). Its two-valued
  `Prop` semantics is `evalu` (F4.3 carries over).
- **F6.4 `MayaModel` is minimal** (the observation above): a `SelfModel` + the
  finiteness enumeration + the §5 possibility layer re-stated over `EOnto`/
  `EFormula` (the two `K`-facts §7 needs — inclusion Eq 76 and consistency — are
  re-proved here in three lines each, since §5's are stated over the un-extended
  `Onto`/`Formula`). The non-duality axioms are **theorem parameters** (F5.1
  spirit), carried only where Eq 114 needs them.
- **F6.5 Scope cut — witness-model results.** Prop 11's *non*-sufficiency
  (Eq 129), §7.5 (Prop 12, Cor 10: Māyā is epistemic, not ontological), and
  Examples 18–19 all require constructing a concrete witness `MayaModel` with
  explicit possibility sets `𝒫_ℓ(s) = {ω_*, ω'}` over the function-type `EOnto`
  (equality of the arbitrary `f`/`d`/`h` components). This is the same
  counterexample-construction cost scoped out for Prop 7 (non-factivity, §5) and
  Example 16 (§6). The *positive* line — the characterisations that are the
  section's theorems — is formalised in full; the necessity half of Prop 11 is
  proved. The witnesses are a bounded, self-contained addition if wanted.
-/

namespace Vedanta
namespace Maya

open Ontology Epistemic NonDuality

universe u v w

variable {n : Nat} {𝒳 : Type u} {𝒮 : Type v}

/-! ## Eq 107–110 — the extended ontology and language -/

/-- **Paper Eq 108** (extended ontology `ω = (f, d, h)`): a §5 possible ontology
`(f, d)` together with a *possible true-Self function* `h : 𝒳 → 𝒳`. -/
structure EOnto (n : Nat) (𝒳 : Type u) extends Onto n 𝒳 where
  /-- A possible true-Self function (the `α`-component of `ω`). -/
  h : 𝒳 → 𝒳

/-- **Paper Eq 107** (extended language `ℒ_{ρ,D,α}`): §5's `Formula` plus the atom
`α(a) = x` (written `salf a x`). -/
inductive EFormula (𝒳 : Type u) : Type u where
  /-- `Eᵢ(x)`. -/
  | eatom : Nat → 𝒳 → EFormula 𝒳
  /-- `D(x,y)`. -/
  | datom : 𝒳 → 𝒳 → EFormula 𝒳
  /-- `α(a) = x` (Eq 110). -/
  | salf : 𝒳 → 𝒳 → EFormula 𝒳
  /-- `¬φ`. -/
  | neg : EFormula 𝒳 → EFormula 𝒳
  /-- `φ ∧ ψ`. -/
  | conj : EFormula 𝒳 → EFormula 𝒳 → EFormula 𝒳

/-- **Paper Eq 110** (truth valuation in an extended ontology), `Prop`-valued.
`v_ω(α(a) = x) = [h a = x]`; the other atoms as in §5's `valu`. -/
def evalu (ω : EOnto n 𝒳) : EFormula 𝒳 → Prop
  | .eatom i x => i ≤ ω.f x
  | .datom x y => ω.d x y
  | .salf a x => ω.h a = x
  | .neg φ => ¬ evalu ω φ
  | .conj φ ψ => evalu ω φ ∧ evalu ω ψ

/-- `ω` sees `x` as *ontologically independent* (Eq 106's semantic content):
positive rank and ground-free. Mirrors §4's `OntoModel.J`, read inside a possible
ontology `ω`. -/
def EOnto.Indep (ω : EOnto n 𝒳) (x : 𝒳) : Prop := 0 < ω.f x ∧ ∀ y, ¬ ω.d x y

/-! ## Eq 106, 112, 113 — the formulas `J(x)`, `Uᵦ`, `Uₐ,ᵦ`

Each is a finite conjunction over `elems` (F6.1). We build them by explicit
recursion and prove one *unfolding* lemma apiece, collapsing the syntax to the
`Indep` predicate. Everything downstream is then semantic. -/

/-- The conjunction `⋀_{y∈ys} ¬D(x,y)`, seeded at `acc`. -/
def negDAll (x : 𝒳) : List 𝒳 → EFormula 𝒳 → EFormula 𝒳
  | [], acc => acc
  | y :: ys, acc => negDAll x ys (acc.conj (EFormula.neg (EFormula.datom x y)))

theorem evalu_negDAll (ω : EOnto n 𝒳) (x : 𝒳) :
    ∀ (ys : List 𝒳) (acc : EFormula 𝒳),
      evalu ω (negDAll x ys acc) ↔ evalu ω acc ∧ ∀ y ∈ ys, ¬ ω.d x y := by
  intro ys
  induction ys with
  | nil => intro acc; exact ⟨fun h => ⟨h, by intro y hy; nomatch hy⟩, fun h => h.1⟩
  | cons y ys ih =>
    intro acc
    rw [negDAll, ih]
    constructor
    · rintro ⟨⟨ha, hy⟩, hrest⟩
      refine ⟨ha, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with h | h
      · exact h ▸ hy
      · exact hrest z h
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, hall y (List.mem_cons.mpr (Or.inl rfl))⟩,
        fun z hz => hall z (List.mem_cons.mpr (Or.inr hz))⟩

/-- **Paper Eq 106** `J(x) := E₁(x) ∧ ⋀_{y∈𝒳} ¬D(x,y)`. -/
def Jf (elems : List 𝒳) (x : 𝒳) : EFormula 𝒳 :=
  negDAll x elems (EFormula.eatom 1 x)

/-- `J(x)` evaluates to independence: with the enumeration complete, `∀ y ∈ elems`
becomes `∀ y`, so `v_ω(J(x)) = 1 ⟺ ω.Indep x`. -/
theorem evalu_Jf (ω : EOnto n 𝒳) (elems : List 𝒳) (complete : ∀ z, z ∈ elems)
    (x : 𝒳) : evalu ω (Jf elems x) ↔ ω.Indep x := by
  rw [Jf, evalu_negDAll]
  constructor
  · rintro ⟨h1, hd⟩
    exact ⟨h1, fun y => hd y (complete y)⟩
  · rintro ⟨h1, hd⟩
    exact ⟨h1, fun y _ => hd y⟩

/-- The conjunction `⋀_{z∈zs, z≠b} ¬J(z)`, seeded at `acc`. The `jf` argument is
the (fixed, full-`elems`) independence formula used for each conjunct. -/
def negJExcept [DecidableEq 𝒳] (elems : List 𝒳) (b : 𝒳) :
    List 𝒳 → EFormula 𝒳 → EFormula 𝒳
  | [], acc => acc
  | z :: zs, acc =>
      negJExcept elems b zs (if z = b then acc else acc.conj (EFormula.neg (Jf elems z)))

theorem evalu_negJExcept [DecidableEq 𝒳] (ω : EOnto n 𝒳) (elems : List 𝒳) (b : 𝒳) :
    ∀ (zs : List 𝒳) (acc : EFormula 𝒳),
      evalu ω (negJExcept elems b zs acc)
        ↔ evalu ω acc ∧ ∀ z ∈ zs, z ≠ b → ¬ evalu ω (Jf elems z) := by
  intro zs
  induction zs with
  | nil => intro acc; exact ⟨fun h => ⟨h, by intro z hz; nomatch hz⟩, fun h => h.1⟩
  | cons z zs ih =>
    intro acc
    rw [negJExcept, ih]
    split
    · next hzb =>
      constructor
      · rintro ⟨ha, hrest⟩
        refine ⟨ha, fun w hw hwb => ?_⟩
        rcases List.mem_cons.mp hw with h | h
        · exact absurd (h ▸ hzb) hwb
        · exact hrest w h hwb
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun w hw => hall w (List.mem_cons.mpr (Or.inr hw))⟩
    · next hzb =>
      constructor
      · rintro ⟨⟨ha, hjz⟩, hrest⟩
        refine ⟨ha, fun w hw hwb => ?_⟩
        rcases List.mem_cons.mp hw with h | h
        · exact h ▸ hjz
        · exact hrest w h hwb
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall z (List.mem_cons.mpr (Or.inl rfl)) hzb⟩,
          fun w hw => hall w (List.mem_cons.mpr (Or.inr hw))⟩

/-- **Paper Eq 112** `Uᵦ := J(b) ∧ ⋀_{x≠b} ¬J(x)` — "Brahman is the *only*
ontologically independent entity". -/
def Ubf [DecidableEq 𝒳] (elems : List 𝒳) (b : 𝒳) : EFormula 𝒳 :=
  negJExcept elems b elems (Jf elems b)

/-- `Uᵦ` evaluates to: `b` is independent and nothing else is. -/
theorem evalu_Ubf [DecidableEq 𝒳] (ω : EOnto n 𝒳) (elems : List 𝒳)
    (complete : ∀ z, z ∈ elems) (b : 𝒳) :
    evalu ω (Ubf elems b) ↔ ω.Indep b ∧ ∀ z, z ≠ b → ¬ ω.Indep z := by
  rw [Ubf, evalu_negJExcept, evalu_Jf ω elems complete]
  constructor
  · rintro ⟨hb, hrest⟩
    refine ⟨hb, fun z hzb => ?_⟩
    rw [← evalu_Jf ω elems complete z]
    exact hrest z (complete z) hzb
  · rintro ⟨hb, hrest⟩
    refine ⟨hb, fun z _ hzb => ?_⟩
    rw [evalu_Jf ω elems complete z]
    exact hrest z hzb

/-- **Paper Eq 113** `Uₐ,ᵦ := Uᵦ ∧ (α(a) = b)` — "Brahman is the only independent
entity, *and my true Self is Brahman*". -/
def Uabf [DecidableEq 𝒳] (elems : List 𝒳) (a b : 𝒳) : EFormula 𝒳 :=
  (Ubf elems b).conj (EFormula.salf a b)

/-- `Uₐ,ᵦ` evaluates to: `b` is the unique independent entity, and `ω`'s true Self
of `a` is `b`. -/
theorem evalu_Uabf [DecidableEq 𝒳] (ω : EOnto n 𝒳) (elems : List 𝒳)
    (complete : ∀ z, z ∈ elems) (a b : 𝒳) :
    evalu ω (Uabf elems a b) ↔ (ω.Indep b ∧ ∀ z, z ≠ b → ¬ ω.Indep z) ∧ ω.h a = b := by
  rw [Uabf]
  show evalu ω (Ubf elems b) ∧ evalu ω (EFormula.salf a b) ↔ _
  rw [evalu_Ubf ω elems complete]
  exact Iff.rfl

/-! ## Def 19–21 over the extended setting — the cognition layer -/

/-- **Paper §7.1.1 model.** A `SelfModel` (§6) + the finiteness enumeration (F6.1)
+ the §5 epistemic possibility layer re-stated over extended ontologies
(F6.4). `𝒫_ℓ(s) = poss ℓ s`, with Axiom 5 (reliability of direct realisation) and
Axiom 6 (inclusion). -/
structure MayaModel (n : Nat) (𝒳 : Type u) (𝒮 : Type v) extends SelfModel n 𝒳 where
  /-- A complete enumeration of `𝒳` (F6.1 — "`𝒳` is finite"). -/
  elems : List 𝒳
  /-- The enumeration lists every entity. -/
  complete : ∀ x, x ∈ elems
  /-- `𝒫_ℓ(s)`, the extended ontologies considered possible in mode `ℓ`, state `s`. -/
  poss : Bool → 𝒮 → EOnto n 𝒳 → Prop
  /-- `𝒫_ℓ(s) ≠ ∅` (Def 19/20). -/
  poss_ne : ∀ ℓ s, ∃ ω, poss ℓ s ω
  /-- **Axiom 5** (reliability): `ω_* ∈ 𝒫_1(s)`. -/
  ax_reliable : ∀ s, poss true s ⟨⟨rank, rank_le, D⟩, alpha⟩
  /-- **Axiom 6** (inclusion): `𝒫_0(s) ⊆ 𝒫_1(s)`. -/
  ax_incl : ∀ s ω, poss false s ω → poss true s ω

/-- The actual extended ontology `ω_* = (ρ, D, α)` (Eq 109). -/
def MayaModel.eActual (M : MayaModel n 𝒳 𝒮) : EOnto n 𝒳 :=
  ⟨⟨M.rank, M.rank_le, M.D⟩, M.alpha⟩

/-- **Paper Def 21** over `ℒ_{ρ,D,α}`: `s ⊨ K(φ;ℓ)` iff `φ` holds in every
extended ontology considered possible in mode `ℓ`. -/
def MayaModel.K (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool) (φ : EFormula 𝒳) : Prop :=
  ∀ ω, M.poss ℓ s ω → evalu ω φ

/-- **Paper Eq 76 / Prop 8(1)** (inclusion), over the extended setting: direct
realisation implies conceptual acceptance. -/
theorem MayaModel.incl (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (φ : EFormula 𝒳) :
    M.K s true φ → M.K s false φ :=
  fun hk ω hω => hk ω (M.ax_incl s ω hω)

/-- **Paper Prop 8(2)** (consistency), over the extended setting. -/
theorem MayaModel.consistent (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool) (φ : EFormula 𝒳) :
    M.K s ℓ φ → ¬ M.K s ℓ (.neg φ) := by
  intro hk hkn
  obtain ⟨ω, hω⟩ := M.poss_ne ℓ s
  exact hkn ω hω (hk ω hω)

/-- **Paper Prop 8(3)** (preservation of entailment), over the extended setting. -/
theorem MayaModel.preservation (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool)
    (φ ψ : EFormula 𝒳) (h : ∀ ω : EOnto n 𝒳, evalu ω φ → evalu ω ψ) :
    M.K s ℓ φ → M.K s ℓ ψ :=
  fun hk ω hω => h ω (hk ω hω)

/-! ## Def 30–33 — projection, concealment, superimposition, and Māyā -/

/-- **Paper Def 30** (Projection, Eq 111): `a` is subject to projection at `s` iff
some actually-dependent entity (`x ∈ 𝒳₁ \ 𝒳_n`) is *conceptually accepted* as
independent. -/
def MayaModel.MP (M : MayaModel n 𝒳 𝒮) (s : 𝒮) : Prop :=
  ∃ x, (0 < M.rank x ∧ M.rank x < n) ∧ M.K s false (Jf M.elems x)

/-- **Paper Def 31** (Concealment, Eq 115): the true nature of reality is concealed
from `a` at `s` (w.r.t. Brahman `b`) iff `a` has *not directly realised* `Uₐ,ᵦ`. -/
def MayaModel.MC [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (a b : 𝒳) : Prop :=
  ¬ M.K s true (Uabf M.elems a b)

/-- **Paper Def 32** (Erroneous self-identification, Eq 116): `a` *conceptually
accepts* the false proposition `α(a) = a` (identifies the Self with the empirical
individuality). -/
def MayaModel.MS (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (a : 𝒳) : Prop :=
  M.K s false (EFormula.salf a a)

/-- **Paper Def 33** (Māyā, Eq 119): `a` is under Māyā iff at least one of
projection, erroneous self-identification, or concealment holds. -/
def MayaModel.Maya [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (a b : 𝒳) : Prop :=
  M.MP s ∨ M.MS s a ∨ M.MC s a b

/-! ## Proposition 10 — projection and superimposition both force concealment -/

/-- Empirical individuals are not Brahman: `ρ(a) < n = ρ(b)`, so `a ≠ b`. -/
theorem MayaModel.emp_ne_brahman (M : MayaModel n 𝒳 𝒮) {a b : 𝒳} (ha : M.Emp a)
    (hb : M.rank b = n) : a ≠ b := by
  intro hab
  obtain ⟨_, hlt⟩ := M.emp_rank a ha
  rw [hab, hb] at hlt
  exact Nat.lt_irrefl n hlt

/-- **Paper Prop 10, Eq 117** (`MP ⟹ MC`). If the individual accepts some
dependent entity as independent, then `Uₐ,ᵦ` — which asserts `b` is the *unique*
independent entity — cannot be directly realised (consistency would be violated).
Needs only `ρ(b) = n`; not the upādhi axioms. -/
theorem MayaModel.MP_imp_MC [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (a : 𝒳)
    {b : 𝒳} (hb : M.rank b = n) (hmp : M.MP s) : M.MC s a b := by
  intro hreal
  obtain ⟨x, ⟨_, hxlt⟩, hkx⟩ := hmp
  -- x ≠ b, since ρ(x) < n = ρ(b)
  have hxb : x ≠ b := by
    intro h; rw [h, hb] at hxlt; exact Nat.lt_irrefl n hxlt
  -- From realisation of Uₐ,ᵦ, conceptually accept ¬J(x).
  have hk0 : M.K s false (Uabf M.elems a b) := M.incl s _ hreal
  have hentail : ∀ ω : EOnto n 𝒳, evalu ω (Uabf M.elems a b) → evalu ω (EFormula.neg (Jf M.elems x)) := by
    intro ω hω
    rw [evalu_Uabf ω M.elems M.complete] at hω
    show ¬ evalu ω (Jf M.elems x)
    rw [evalu_Jf ω M.elems M.complete]
    exact hω.1.2 x hxb
  have hknx : M.K s false (EFormula.neg (Jf M.elems x)) := M.preservation s false _ _ hentail hk0
  exact M.consistent s false (Jf M.elems x) hkx hknx

/-- **Paper Prop 10, Eq 118** (`MS ⟹ MC`). If the individual accepts `α(a) = a`,
then `Uₐ,ᵦ` (which entails `α(a) = b`) cannot be realised: a conceptually-possible
ontology would need `h(a) = a` and `h(a) = b`, forcing `a = b`, impossible.
Needs only `ρ(b) = n` and `a` empirical. -/
theorem MayaModel.MS_imp_MC [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) {a b : 𝒳}
    (ha : M.Emp a) (hb : M.rank b = n) (hms : M.MS s a) : M.MC s a b := by
  intro hreal
  have hk0 : M.K s false (Uabf M.elems a b) := M.incl s _ hreal
  -- From Uₐ,ᵦ, conceptually accept α(a) = b.
  have hentail : ∀ ω : EOnto n 𝒳, evalu ω (Uabf M.elems a b) → evalu ω (EFormula.salf a b) := by
    intro ω hω; rw [evalu_Uabf ω M.elems M.complete] at hω; exact hω.2
  have hkb : M.K s false (EFormula.salf a b) := M.preservation s false _ _ hentail hk0
  -- A conceptually-possible ontology gives h(a)=a and h(a)=b, so a=b.
  obtain ⟨ω, hω⟩ := M.poss_ne false s
  have h1 : ω.h a = a := hms ω hω
  have h2 : ω.h a = b := hkb ω hω
  exact M.emp_ne_brahman ha hb (h1 ▸ h2)

/-! ## Theorem 10 — Māyā is exactly concealment -/

/-- **Paper Theorem 10** (Characterisation of Māyā, Eq 120/121): an empirical
individual is under Māyā **iff** the true nature of reality is concealed from them
— equivalently, iff they have not directly realised `Uₐ,ᵦ`. Projection and
erroneous self-identification are sufficient but not necessary (both collapse into
concealment by Prop 10). -/
theorem MayaModel.maya_iff_concealment [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮)
    {a b : 𝒳} (ha : M.Emp a) (hb : M.rank b = n) :
    M.Maya s a b ↔ M.MC s a b := by
  constructor
  · rintro (hmp | hms | hmc)
    · exact M.MP_imp_MC s a hb hmp
    · exact M.MS_imp_MC s ha hb hms
    · exact hmc
  · intro hmc
    exact Or.inr (Or.inr hmc)

/-- **Paper Corollary 9** (Māyā via possible ontologies, Eq 122): `a` is under
Māyā iff some ontology in `𝒫_1(s)` falsifies `Uₐ,ᵦ`. -/
theorem MayaModel.maya_iff_exists [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮)
    {a b : 𝒳} (ha : M.Emp a) (hb : M.rank b = n) :
    M.Maya s a b ↔ ∃ ω, M.poss true s ω ∧ ¬ evalu ω (Uabf M.elems a b) := by
  rw [M.maya_iff_concealment s ha hb]
  constructor
  · intro hmc
    rcases Classical.em (∃ ω, M.poss true s ω ∧ ¬ evalu ω (Uabf M.elems a b)) with h | h
    · exact h
    · exact absurd (fun ω hω =>
        (Classical.em (evalu ω (Uabf M.elems a b))).elim id
          (fun hev => absurd ⟨ω, hω, hev⟩ h)) hmc
  · rintro ⟨ω, hω, hev⟩ hK
    exact hev (hK ω hω)

/-! ## Def 34–35 + Theorem 11 — non-dual realisation and liberation -/

/-- **Paper Def 34** (Non-dual realisation, Eq 123): `a` has attained non-dual
realisation at `s` iff they *directly realise* `Uₐ,ᵦ`. -/
def MayaModel.NR [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (a b : 𝒳) : Prop :=
  M.K s true (Uabf M.elems a b)

/-- **Paper Def 35** (Liberation, Eq 125): `a` is liberated at `s` iff Māyā is
absent. -/
def MayaModel.Lib [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) (a b : 𝒳) : Prop :=
  ¬ M.Maya s a b

/-- **Paper Theorem 11** (Characterisation of Liberation, Eq 126): an empirical
individual is liberated **iff** they have attained non-dual realisation. Liberation
is not *becoming* Brahman — it is *realising* the identity `Uₐ,ᵦ` that already
holds (Eq 114). -/
theorem MayaModel.lib_iff_realization [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮)
    {a b : 𝒳} (ha : M.Emp a) (hb : M.rank b = n) :
    M.Lib s a b ↔ M.NR s a b := by
  rw [MayaModel.Lib, M.maya_iff_concealment s ha hb, MayaModel.MC, MayaModel.NR]
  constructor
  · intro h
    rcases Classical.em (M.K s true (Uabf M.elems a b)) with hk | hk
    · exact hk
    · exact absurd hk h
  · intro hk hnk; exact hnk hk

/-! ## Proposition 11 — conceptual acceptance is necessary for liberation -/

/-- **Paper Proposition 11** (necessity, Eq 128): liberation *requires* conceptual
acceptance of non-duality, `K(Uₐ,ᵦ; 0)`. (The paper's *non*-sufficiency, Eq 129,
is a witness-model counterexample — F6.5.) -/
theorem MayaModel.lib_imp_accept [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮)
    {a b : 𝒳} (ha : M.Emp a) (hb : M.rank b = n) (hlib : M.Lib s a b) :
    M.K s false (Uabf M.elems a b) :=
  M.incl s _ ((M.lib_iff_realization s ha hb).mp hlib)

/-! ## Eq 114 — `Uₐ,ᵦ` is true in reality (needs the upādhi axioms)

The one place §7 uses §6's non-duality (F6.4). Carried, like §6, as the three
axiom hypotheses over a limiting-qualification function `L`. -/

variable {𝒬 : Type w}

/-- **Paper Eq 114**: in the *actual* ontology, `Uₐ,ᵦ` is true for every empirical
individual — Brahman is the unique independent entity (Thm 7 / Cor 5) and the true
Self of `a` is Brahman (Thm 8). This is why liberation "realises an identity that
already holds". -/
theorem MayaModel.eq114_actual [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (L : 𝒳 → 𝒬 → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) {b : 𝒳} (hb : M.rank b = n)
    {a : 𝒳} (ha : M.Emp a) : evalu M.eActual (Uabf M.elems a b) := by
  rw [evalu_Uabf M.eActual M.elems M.complete]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- b is independent in reality: ρ(b) = n ⟹ J(b)
    have hJb : M.J b := (M.J_iff_top b).mpr hb
    exact ⟨hJb.1, fun y hy => hJb.2 ⟨y, hy⟩⟩
  · -- nothing else is independent: J(z) ⟺ z = b (Cor 5)
    intro z hzb hIz
    have hJz : M.J z := ⟨hIz.1, fun ⟨y, hy⟩ => hIz.2 y hy⟩
    exact hzb ((M.indep_iff_brahman L h9 h7 hb z).mp hJz)
  · -- the true Self of a is b (Thm 8)
    exact M.alpha_eq_top L h7 h8 h9 hb ha

end Maya
end Vedanta
