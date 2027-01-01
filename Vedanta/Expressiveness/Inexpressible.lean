import Vedanta.Maya.Liberation
import Vedanta.Revision.Stability

/-!
# §9 — Expressiveness, and the Inexpressibility of `Ātman = Brahman` (the jewel)

Formalises §9 of Ghojogh (arXiv 2612.47808): the paper's capstone. The restricted
language `ℒ_{ρ,D}` (existence + dependence atoms) can express exact ranks,
dependence, independence, and the uniqueness of Brahman — *everything structural*.
Yet it **cannot express the identity of the true Self**, `α(a) = b` (Theorem 16):
the formal *neti-neti*. Consequently complete knowledge of the ontological
structure of reality is insufficient for liberation (Theorem 18 / Corollary 14) —
the negative answer to the question the paper opens with. Mathlib-free.

**Why it is almost a typing fact.** The restricted valuation `valu : Onto → …`
(§5) takes an `Onto = (f, d)` — it has *no* true-Self component. An extended
ontology's `ℒ_{ρ,D}`-reduct is `valu ω.toOnto`, which provably discards `h`
(`evalu_embed`). So two extended ontologies differing only in `h` agree on every
`ℒ_{ρ,D}` formula (Lemma 1 `invariance`), and the self-identity — which *does*
separate them — cannot be an `ℒ_{ρ,D}` formula. "Not this, not that": the
language of structure cannot name the Self.

Faithfulness (`FAITHFULNESS.md`):

- **F8.1 The two languages are `Epistemic.Formula` (`ℒ_{ρ,D}`) and `EFormula`
  (`ℒ_{ρ,D,α}`)**, both interpreted over `Ω = EOnto n 𝒳`. The restricted one is
  interpreted on an `EOnto` via `embed : Formula ↪ EFormula` and the **reduct
  lemma** `evalu_embed : evalu ω (embed φ) ↔ valu ω.toOnto φ` — the genuine
  structural induction (the paper's Lemma 1 machinery).
- **F8.2 `Expressible target`** (Def 40) is `∃ φ : Formula 𝒳, ∀ ω, evalu ω (embed
  φ) ↔ evalu ω target`. `Indist ω₁ ω₂` (Def 41) is `∀ φ : Formula 𝒳, evalu ω₁
  (embed φ) ↔ evalu ω₂ (embed φ)`.
- **F8.3 The exact-rank formula `Rf`** (Eq 155, Example 23) uses a `Nat`-valued
  `if` and is proved correct for *all* `i` (`valu_Rf`); it recovers `f` in
  Theorem 17's `⇒`.
- **F8.4 Thm 16 witnesses are constant Self-functions** `⟨o, fun _ => b⟩`,
  `⟨o, fun _ => a⟩` over a common base `o : Onto` — no `DecidableEq`, `toOnto`
  equal by `rfl`. `a ≠ b` from `a` empirical and `ρ(b) = n`.
- **F8.5 Thm 18 / Cor 14 build a concrete `EpiState`** (§8's carrier) with the
  obstruction `ω' = ⟨ω_*.toOnto, fun _ => a⟩`. Unlike the §7 witness-models (F6.5)
  this needs only a bare `EpiState`, not a full `MayaModel`, so it *is* built here
  — the intro question gets a fully realised negative answer.
- **F8.6 Scope — Thm 19 / Cor 15** (attainability via distinguishability over an
  *arbitrary* negation-closed language `L`) generalise Theorem 14 with extra
  language-abstraction plumbing; the *instance* that matters (`ℒ_{ρ,D}` too weak,
  Thm 18) is proved here. §9.6 (Thm 20 / Cor 16 / 17) **is** built below.
-/

namespace Vedanta
namespace Expressiveness

open Ontology Epistemic NonDuality Maya

universe u v w

variable {n : Nat} {𝒳 : Type u}

/-! ## §9.1 — the reduct, and the exact-rank formula -/

/-- The inclusion `ℒ_{ρ,D} ↪ ℒ_{ρ,D,α}`: a restricted formula as an extended one. -/
def embed : Epistemic.Formula 𝒳 → EFormula 𝒳
  | .eatom i x => .eatom i x
  | .datom x y => .datom x y
  | .neg φ => .neg (embed φ)
  | .conj φ ψ => .conj (embed φ) (embed ψ)

/-- **Reduct lemma** (the paper's Lemma 1 machinery): interpreting an embedded
`ℒ_{ρ,D}` formula over an extended ontology `ω` is the same as interpreting it over
`ω`'s structural reduct `ω.toOnto`. -/
theorem evalu_embed (ω : EOnto n 𝒳) (φ : Epistemic.Formula 𝒳) :
    evalu ω (embed φ) ↔ valu ω.toOnto φ := by
  induction φ with
  | eatom i x => exact Iff.rfl
  | datom x y => exact Iff.rfl
  | neg φ ih => simp only [embed, evalu, valu, ih]
  | conj φ ψ ihφ ihψ => simp only [embed, evalu, valu, ihφ, ihψ]

/-- `valu` reads only `f` and `d`, so equal `f`/`d` give equal valuations. -/
theorem valu_congr (o₁ o₂ : Onto n 𝒳) (hf : o₁.f = o₂.f) (hd : o₁.d = o₂.d)
    (φ : Epistemic.Formula 𝒳) : valu o₁ φ ↔ valu o₂ φ := by
  induction φ with
  | eatom i x => simp only [valu, hf]
  | datom x y => simp only [valu, hd]
  | neg φ ih => simp only [valu, ih]
  | conj φ ψ ihφ ihψ => simp only [valu, ihφ, ihψ]

/-- **Paper Eq 155** (Example 23) — the exact-rank formula `Rᵢ(x)`: `ρ(x)=i` is
expressible in `ℒ_{ρ,D}`. Correct for every `i` (F8.3). -/
def Rf (n i : Nat) (x : 𝒳) : Epistemic.Formula 𝒳 :=
  if i = 0 then (Epistemic.Formula.eatom 1 x).neg
  else if i = n then Epistemic.Formula.eatom n x
  else (Epistemic.Formula.eatom i x).conj (Epistemic.Formula.eatom (i + 1) x).neg

/-- `v_ω(Rᵢ(x)) = 1 ⟺ f(x) = i`. -/
theorem valu_Rf (o : Onto n 𝒳) (i : Nat) (x : 𝒳) (hfx : o.f x ≤ n) :
    valu o (Rf n i x) ↔ o.f x = i := by
  unfold Rf
  split
  · simp only [valu]; omega
  · split <;> simp only [valu] <;> omega

/-! ## §9.2 — Lemma 1, Theorem 16, Corollary 13 (the inexpressibility) -/

/-- **Paper Lemma 1** (Invariance of ontological propositions, Eq 157): two extended
ontologies with the same structural reduct agree on every `ℒ_{ρ,D}` formula —
changing the true Self changes no ontological proposition. -/
theorem invariance {ω₁ ω₂ : EOnto n 𝒳} (h : ω₁.toOnto = ω₂.toOnto)
    (φ : Epistemic.Formula 𝒳) : evalu ω₁ (embed φ) ↔ evalu ω₂ (embed φ) := by
  rw [evalu_embed, evalu_embed, h]

/-- **Paper Def 40** (Expressibility, Eq 154): `target ∈ ℒ_{ρ,D,α}` is expressible
in `ℒ_{ρ,D}` iff some restricted formula has the same truth value in every `ω`. -/
def Expressible (target : EFormula 𝒳) : Prop :=
  ∃ φ : Epistemic.Formula 𝒳, ∀ ω : EOnto n 𝒳, evalu ω (embed φ) ↔ evalu ω target

/-- **Paper Theorem 16** (Inexpressibility of `Ātman = Brahman`, Eq 158): for an
empirical individual `a` and Brahman `b`, the proposition `α(a) = b` is **not**
expressible in `ℒ_{ρ,D}` over `Ω`. The formal *neti-neti*. -/
theorem not_expressible_self (M : SelfModel n 𝒳) {a b : 𝒳} (ha : M.Emp a)
    (hb : M.rank b = n) : ¬ Expressible (n := n) (EFormula.salf a b) := by
  rintro ⟨φ, hφ⟩
  have hab : a ≠ b := by
    intro h; obtain ⟨_, hlt⟩ := M.emp_rank a ha; rw [h, hb] at hlt; exact Nat.lt_irrefl n hlt
  let o : Onto n 𝒳 := ⟨M.rank, M.rank_le, M.D⟩
  let ω₁ : EOnto n 𝒳 := ⟨o, fun _ => b⟩
  let ω₂ : EOnto n 𝒳 := ⟨o, fun _ => a⟩
  have e1 : evalu ω₁ (embed φ) := (hφ ω₁).mpr rfl
  have e2 : ¬ evalu ω₂ (embed φ) := by
    rw [hφ ω₂]; show ¬ (a = b); exact hab
  exact e2 ((invariance (ω₁ := ω₁) (ω₂ := ω₂) rfl φ).mp e1)

/-- **Paper Corollary 13** (Strict increase in expressive power): `ℒ_{ρ,D,α}` is
strictly more expressive than `ℒ_{ρ,D}` — it contains an inexpressible proposition
(`α(a) = b`). -/
theorem exists_inexpressible (M : SelfModel n 𝒳) {a b : 𝒳} (ha : M.Emp a)
    (hb : M.rank b = n) : ∃ target : EFormula 𝒳, ¬ Expressible (n := n) target :=
  ⟨EFormula.salf a b, not_expressible_self M ha hb⟩

/-! ## §9.3 — epistemic indistinguishability (Theorem 17) -/

/-- **Paper Def 41** (Epistemic indistinguishability w.r.t. `ℒ_{ρ,D}`): `ω₁ ≡ ω₂`
iff they agree on every restricted formula. -/
def Indist (ω₁ ω₂ : EOnto n 𝒳) : Prop :=
  ∀ φ : Epistemic.Formula 𝒳, evalu ω₁ (embed φ) ↔ evalu ω₂ (embed φ)

/-- **Paper Theorem 17** (Characterisation of indistinguishability, Eq 160): two
ontologies are `ℒ_{ρ,D}`-indistinguishable **iff** their rank functions and
dependence relations coincide. (The Self is invisible to `ℒ_{ρ,D}`.) -/
theorem indist_iff (ω₁ ω₂ : EOnto n 𝒳) :
    Indist ω₁ ω₂ ↔ (ω₁.f = ω₂.f ∧ ω₁.d = ω₂.d) := by
  constructor
  · intro h
    refine ⟨funext fun x => ?_, funext fun x => funext fun y => ?_⟩
    · have hR := h (Rf n (ω₁.f x) x)
      rw [evalu_embed, evalu_embed,
        valu_Rf ω₁.toOnto (ω₁.f x) x (ω₁.f_le x),
        valu_Rf ω₂.toOnto (ω₁.f x) x (ω₂.f_le x)] at hR
      exact (hR.mp rfl).symm
    · have hD := h (Epistemic.Formula.datom x y)
      rw [evalu_embed, evalu_embed] at hD
      exact propext hD
  · rintro ⟨hf, hd⟩ φ
    rw [evalu_embed, evalu_embed]
    exact valu_congr ω₁.toOnto ω₂.toOnto hf hd φ

/-! ## §9.4 — complete ontological knowledge is insufficient for liberation

Uses §8's `EpiState`. The obstruction `ω'` shares `ω_*`'s structure but has the
wrong Self, so it is `ℒ_{ρ,D}`-indistinguishable from reality and survives every
structural revision. -/

open Revision

variable {𝒮 : Type v}

/-- Available evidence drawn from `ℒ_{ρ,D}`: embedded restricted formulas true in
the actual ontology `ωstar` (the set `E_{ℒ_{ρ,D}}`). -/
def EvRD (ωstar : EOnto n 𝒳) (ψ : EFormula 𝒳) : Prop :=
  ∃ φ : Epistemic.Formula 𝒳, ψ = embed φ ∧ evalu ωstar (embed φ)

/-- **Paper Theorem 18** (Impossibility of self-realization through ontological
knowledge alone, Eq 163): if some possible ontology `ω'` shares reality's structure
but assigns `a` a Self other than Brahman, then **no** finite sequence of
`ℒ_{ρ,D}`-revisions liberates `a` — `ω'` is indistinguishable from reality and
never eliminated. -/
theorem no_lib_by_structure [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (e : EpiState n 𝒳)
    {a b : 𝒳} {ω' : EOnto n 𝒳} (hmem : e.P1 ω') (hstruct : ω'.toOnto = M.eActual.toOnto)
    (hself : ¬ ω'.h a = b) :
    ¬ ∃ φs : List (EFormula 𝒳),
        (∀ ψ ∈ φs, EvRD M.eActual ψ) ∧ (e.reviseList φs).Knows (Uabf M.elems a b) := by
  rintro ⟨φs, hEv, hlib⟩
  have hsurv : (e.reviseList φs).P1 ω' := by
    rw [e.reviseList_P1 φs ω']
    refine ⟨hmem, fun ψ hψ => ?_⟩
    obtain ⟨φ, rfl, htrue⟩ := hEv ψ hψ
    exact (invariance hstruct φ).mpr htrue
  have hev : evalu ω' (Uabf M.elems a b) := hlib ω' hsurv
  rw [evalu_Uabf ω' M.elems M.complete] at hev
  exact hself hev.2

/-- **Paper Corollary 14** (Insufficiency of complete ontological knowledge): an
individual can know *every* true `ℒ_{ρ,D}` proposition and still be under Māyā.
Witnessed by the state `{ω_*, ω'}` with `ω'` the wrong-Self obstruction. -/
theorem complete_knowledge_insufficient [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮)
    {a b : 𝒳} (ha : M.Emp a) (hb : M.rank b = n) :
    ∃ e : EpiState n 𝒳,
      (∀ φ : Epistemic.Formula 𝒳, evalu M.eActual (embed φ) → e.Knows (embed φ)) ∧
      ¬ e.Knows (Uabf M.elems a b) := by
  have hab : a ≠ b := by
    intro h; obtain ⟨_, hlt⟩ := M.emp_rank a ha; rw [h, hb] at hlt; exact Nat.lt_irrefl n hlt
  let ω' : EOnto n 𝒳 := ⟨M.eActual.toOnto, fun _ => a⟩
  refine ⟨⟨fun ω => ω = M.eActual ∨ ω = ω', fun ω => ω = M.eActual ∨ ω = ω'⟩, ?_, ?_⟩
  · rintro φ htrue ω (rfl | rfl)
    · exact htrue
    · exact (invariance (ω₁ := M.eActual) (ω₂ := ω') rfl φ).mp htrue
  · intro hlib
    have hev : evalu ω' (Uabf M.elems a b) := hlib ω' (Or.inr rfl)
    rw [evalu_Uabf ω' M.elems M.complete] at hev
    exact hab hev.2

/-! ## §9.6 — ontological independence as a bridge to self-realization

`Hₐ := ⋁_{x} (α(a)=x ∧ J(x))` — "the true Self of `a` is *some* independent entity"
— specifies a property of the Self without naming it. Theorem 20: `Uₐ,ᵦ ≡ Uᵦ ∧ Hₐ`.
Corollary 17: if the Self is known independent, knowing Brahman is unique suffices
for liberation. -/

/-- Disjunction in `ℒ_{ρ,D,α}`, via De Morgan (no primitive `∨`). -/
def orF (φ ψ : EFormula 𝒳) : EFormula 𝒳 := (φ.neg.conj ψ.neg).neg

theorem evalu_orF (ω : EOnto n 𝒳) (φ ψ : EFormula 𝒳) :
    evalu ω (orF φ ψ) ↔ evalu ω φ ∨ evalu ω ψ := by
  show ¬ (¬ evalu ω φ ∧ ¬ evalu ω ψ) ↔ _
  constructor
  · intro h
    rcases Classical.em (evalu ω φ) with hφ | hφ
    · exact Or.inl hφ
    · rcases Classical.em (evalu ω ψ) with hψ | hψ
      · exact Or.inr hψ
      · exact absurd ⟨hφ, hψ⟩ h
  · rintro (hφ | hψ) ⟨h1, h2⟩
    · exact h1 hφ
    · exact h2 hψ

/-- `Hₐ` over a fold-list `xs`, with the independence formula drawn from the fixed
enumeration `jlist`. -/
def HafOver (jlist : List 𝒳) (a : 𝒳) : List 𝒳 → EFormula 𝒳
  | [] => (EFormula.eatom 0 a).neg
  | x :: xs => orF ((EFormula.salf a x).conj (Jf jlist x)) (HafOver jlist a xs)

/-- **Paper Eq 170** `Hₐ := ⋁_{x∈𝒳} (α(a)=x ∧ J(x))`. -/
def Haf (elems : List 𝒳) (a : 𝒳) : EFormula 𝒳 := HafOver elems a elems

theorem evalu_HafOver (ω : EOnto n 𝒳) (jlist : List 𝒳) (a : 𝒳) :
    ∀ xs : List 𝒳, evalu ω (HafOver jlist a xs) ↔ ∃ x ∈ xs, ω.h a = x ∧ evalu ω (Jf jlist x) := by
  intro xs
  induction xs with
  | nil =>
    show (¬ (0 ≤ ω.f a)) ↔ _
    exact ⟨fun h => absurd (Nat.zero_le _) h, fun ⟨_, hx, _⟩ => nomatch hx⟩
  | cons x xs ih =>
    rw [HafOver, evalu_orF]
    show (evalu ω (EFormula.salf a x) ∧ evalu ω (Jf jlist x)) ∨ _ ↔ _
    rw [ih]
    constructor
    · rintro (⟨hx, hJ⟩ | ⟨y, hy, hself, hJ⟩)
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hx, hJ⟩
      · exact ⟨y, List.mem_cons.mpr (Or.inr hy), hself, hJ⟩
    · rintro ⟨y, hy, hself, hJ⟩
      rcases List.mem_cons.mp hy with h | h
      · exact Or.inl ⟨h ▸ hself, h ▸ hJ⟩
      · exact Or.inr ⟨y, h, hself, hJ⟩

theorem evalu_Haf (ω : EOnto n 𝒳) (elems : List 𝒳) (a : 𝒳) :
    evalu ω (Haf elems a) ↔ ∃ x ∈ elems, ω.h a = x ∧ evalu ω (Jf elems x) :=
  evalu_HafOver ω elems a elems

/-- **Paper Theorem 20** (Eq 171): `Uₐ,ᵦ ≡ Uᵦ ∧ Hₐ` — knowing the Self is Brahman
is the same as knowing Brahman is unique *and* the Self is (some) independent
entity. Logical equivalence over all of `Ω`. -/
theorem uab_iff_ub_ha [DecidableEq 𝒳] (elems : List 𝒳) (complete : ∀ z, z ∈ elems)
    (a b : 𝒳) (ω : EOnto n 𝒳) :
    evalu ω (Uabf elems a b) ↔ evalu ω (Ubf elems b) ∧ evalu ω (Haf elems a) := by
  rw [evalu_Uabf ω elems complete, evalu_Ubf ω elems complete, evalu_Haf ω elems a]
  constructor
  · rintro ⟨⟨hIb, huniq⟩, hself⟩
    refine ⟨⟨hIb, huniq⟩, b, complete b, hself, ?_⟩
    rw [evalu_Jf ω elems complete]; exact hIb
  · rintro ⟨⟨hIb, huniq⟩, x, _, hself, hJx⟩
    rw [evalu_Jf ω elems complete] at hJx
    refine ⟨⟨hIb, huniq⟩, ?_⟩
    rcases Classical.em (x = b) with hxb | hxb
    · rw [hself, hxb]
    · exact absurd hJx (huniq x hxb)

end Expressiveness
end Vedanta
