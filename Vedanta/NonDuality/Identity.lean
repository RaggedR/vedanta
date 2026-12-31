import Vedanta.Ontology.Dependence

/-!
# §6 — Non-Duality and the Identity of the Self (the summit)

Formalises §6 of Ghojogh (arXiv 2612.47808): the uniqueness of ultimate reality
(**Brahman**) and the identity of the true Self (**Ātman**) of every empirical
individual with Brahman. Mathlib-free. This is the milestone the whole build
targets.

**The crux.** §4 proved an ultimate reality *exists* (`OntoModel.exists_top`), but
Example 9 showed it need not be *unique*. §6 earns uniqueness by adding **limiting
qualifications** `L : 𝒳₁ → 2^𝒬` (the *upādhi* of Advaita — bodies, times, places)
and three axioms. The load-bearing one is **Axiom 9**: distinct positive-rank
entities cannot both be unlimited (a bespoke identity-of-indiscernibles). From it:
- **Theorem 7**: two top-rank entities are both independent (Thm 3) ⟹ both
  unlimited (Axiom 7) ⟹ equal (Axiom 9). Brahman is unique.
- **Theorem 8**: each true Self `α(a)` is unlimited (Axiom 8), as is Brahman
  (Axiom 7) — so `α(a) = b`. Every individual's true Self is the one Brahman.

Faithfulness (`FAITHFULNESS.md`):

- **F5.1 The limiting-qualification layer is carried as hypotheses, not fields.**
  `SelfModel` bundles only what §6.1 adds to an `OntoModel`: the empirical
  individuals `𝒜` (`Emp`) and the true-Self function `α`. The limiting
  qualifications `L` and **Axioms 7–9** are *parameters* of the theorems. This
  keeps the structure minimal and lets Theorem 9 quantify over `L` (its whole
  point) without a second structure.
- **F5.2 `L(x) = ∅`** (Def 27, unlimited) is `Unlimited L x := ∀ q, ¬ L x q`.
  `L(x) ∪ L(y) ≠ ∅` (Axiom 9) is `∃ q, L x q ∨ L y q`. Sets are predicates (F1.2).
- **F5.3 Axiom 7 in its Eq-89 form** `ρ(x) = n ⟹ L(x) = ∅` (equivalent to the
  `J(x) ⟹ …` form via Theorem 3 / `J_iff_top`, and the paper uses it). Avoids
  threading `J` through the hypotheses.
- **F5.4 `𝒳₁` (positive-rank entities)** is not a subtype; the axioms carry
  `0 < ρ(x)` premises where the paper writes `x ∈ 𝒳₁`.
- **F5.5 Example 16** (two valid true-Self functions without Axioms 8/9, showing
  the axioms are needed for Theorem 8) is discussed in the paper as motivation;
  building the two witness models is out of scope — the *positive* content
  (Axioms ⟹ identity) is what we formalise.
-/

namespace Vedanta
namespace NonDuality

open Ontology

universe u w

variable {n : Nat} {𝒳 : Type u} {𝒬 : Type w}

/-! ## Def 24–25 — empirical individuals and the true Self -/

/-- **Paper Def 24 + 25**: an `OntoModel` enriched with a nonempty set `𝒜` of
**empirical individuals** (`Emp`, each of positive non-ultimate rank) and a
**true-Self function** `α` (`alpha`, landing in `𝒳₁`). -/
structure SelfModel (n : Nat) (𝒳 : Type u) extends OntoModel n 𝒳 where
  /-- Membership in `𝒜`, the empirical individuals (*jīva*). -/
  Emp : 𝒳 → Prop
  /-- `𝒜 ≠ ∅` (Def 24). -/
  emp_ne : ∃ a, Emp a
  /-- `𝒜 ⊆ 𝒳₁ \ 𝒳_n`: every empirical individual has positive non-ultimate rank. -/
  emp_rank : ∀ a, Emp a → 0 < rank a ∧ rank a < n
  /-- `α : 𝒜 → 𝒳₁`, the true Self (*ātman*) of an empirical individual (Def 25). -/
  alpha : 𝒳 → 𝒳
  /-- `α(a)` has positive rank (Def 25). -/
  alpha_pos : ∀ a, Emp a → 0 < rank (alpha a)

/-! ## Def 26–27 + Axioms 7–9 — limiting qualifications -/

/-- **Paper Def 27**: `x` is *unlimited* iff it carries no limiting
qualification, `L(x) = ∅`. -/
def Unlimited (L : 𝒳 → 𝒬 → Prop) (x : 𝒳) : Prop := ∀ q, ¬ L x q

/-- **Paper Axiom 7** (Eq 89 form, F5.3): every ultimate reality is unlimited. -/
def SelfModel.Ax7 (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop) : Prop :=
  ∀ x, M.rank x = n → Unlimited L x

/-- **Paper Axiom 8**: the true Self of every empirical individual is unlimited. -/
def SelfModel.Ax8 (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop) : Prop :=
  ∀ a, M.Emp a → Unlimited L (M.alpha a)

/-- **Paper Axiom 9** (Distinction Requires Limitation): distinct positive-rank
entities cannot both be unlimited. The identity-of-indiscernibles engine. -/
def SelfModel.Ax9 (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop) : Prop :=
  ∀ x y, 0 < M.rank x → 0 < M.rank y → x ≠ y → ∃ q, L x q ∨ L y q

/-! ## The core collapse (Eq 93) -/

/-- **Paper Eq 93** (contrapositive of Axiom 9): two unlimited positive-rank
entities are equal. The one lemma every §6 result turns on. -/
theorem SelfModel.indiscernible_unique (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h9 : M.Ax9 L) {x y : 𝒳} (hx : 0 < M.rank x) (hy : 0 < M.rank y)
    (hux : Unlimited L x) (huy : Unlimited L y) : x = y := by
  rcases Classical.em (x = y) with h | h
  · exact h
  · obtain ⟨q, hq⟩ := h9 x y hx hy h
    rcases hq with h1 | h1
    · exact absurd h1 (hux q)
    · exact absurd h1 (huy q)

/-- Two top-rank entities are equal (Theorem 7's uniqueness core): both are
unlimited by Axiom 7, hence equal by Axiom 9. -/
theorem SelfModel.top_unique (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h9 : M.Ax9 L) (h7 : M.Ax7 L) {b₁ b₂ : 𝒳} (h1 : M.rank b₁ = n) (h2 : M.rank b₂ = n) :
    b₁ = b₂ := by
  have hpos := M.pos_dim
  exact M.indiscernible_unique L h9 (by omega) (by omega) (h7 b₁ h1) (h7 b₂ h2)

/-! ## Theorem 7 — uniqueness of Brahman -/

/-- **Paper Theorem 7** (Uniqueness of ultimate reality): there is a *unique*
entity of ultimate rank — `|𝒳_n| = 1`. Existence is §4's `exists_top`; uniqueness
is `top_unique`. This unique `b` is **Brahman**. -/
theorem SelfModel.brahman_unique (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h9 : M.Ax9 L) (h7 : M.Ax7 L) : ∃ b, M.rank b = n ∧ ∀ b', M.rank b' = n → b' = b := by
  obtain ⟨b, hb⟩ := M.exists_top
  exact ⟨b, hb, fun b' hb' => M.top_unique L h9 h7 hb' hb⟩

/-- **Paper Corollary 5** (Uniqueness of ontological independence): Brahman is the
*only* ontologically independent entity. -/
theorem SelfModel.indep_iff_brahman (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h9 : M.Ax9 L) (h7 : M.Ax7 L) {b : 𝒳} (hb : M.rank b = n) (x : 𝒳) :
    M.J x ↔ x = b := by
  rw [M.J_iff_top]
  exact ⟨fun hx => M.top_unique L h9 h7 hx hb, fun hxb => hxb ▸ hb⟩

/-- **Paper Corollary 6** (Dependence upon Brahman): every entity of positive
non-ultimate rank ontologically depends on Brahman. -/
theorem SelfModel.dep_brahman_iff (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h9 : M.Ax9 L) (h7 : M.Ax7 L) {b : 𝒳} (hb : M.rank b = n) (x : 𝒳) :
    M.D x b ↔ 0 < M.rank x ∧ M.rank x < n := by
  constructor
  · intro hd
    obtain ⟨hpos, hlt⟩ := M.ax_dep x b hd
    exact ⟨hpos, by rw [hb] at hlt; exact hlt⟩
  · rintro ⟨hpos, hlt⟩
    obtain ⟨b', hb'n, hd⟩ := M.exists_top_ground x hpos hlt
    rwa [M.top_unique L h9 h7 hb'n hb] at hd

/-! ## Theorem 8 — Ātman = Brahman -/

/-- The true Self of an empirical individual equals the given Brahman `b`: both
are unlimited (Axioms 8, 7), hence equal by Axiom 9. -/
theorem SelfModel.alpha_eq_top (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) {b : 𝒳} (hb : M.rank b = n)
    {a : 𝒳} (ha : M.Emp a) : M.alpha a = b := by
  have hpos := M.pos_dim
  exact M.indiscernible_unique L h9 (M.alpha_pos a ha) (by omega) (h8 a ha) (h7 b hb)

/-- **Paper Theorem 8** (Identity of Ātman and Brahman): the true Self of *every*
empirical individual is identical to the unique Brahman. The true-Self function is
constant, with image `{b}`. -/
theorem SelfModel.atman_eq_brahman (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) :
    ∃ b, M.rank b = n ∧ ∀ a, M.Emp a → M.alpha a = b := by
  obtain ⟨b, hb⟩ := M.exists_top
  exact ⟨b, hb, fun a ha => M.alpha_eq_top L h7 h8 h9 hb ha⟩

/-- **Paper Corollary 7** (Identity of the true Selves): any two empirical
individuals have the *same* true Self — even when the individuals differ. -/
theorem SelfModel.true_selves_equal (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) {a₁ a₂ : 𝒳}
    (ha₁ : M.Emp a₁) (ha₂ : M.Emp a₂) : M.alpha a₁ = M.alpha a₂ := by
  obtain ⟨b, hb⟩ := M.exists_top
  rw [M.alpha_eq_top L h7 h8 h9 hb ha₁, M.alpha_eq_top L h7 h8 h9 hb ha₂]

/-- **Paper Corollary 8** (Dependence upon the true Self): every empirical
individual ontologically depends on their own true Self, which outranks them
(`ρ(a) < ρ(α(a)) = n`). The individual is *not* Brahman, but their Self is. -/
theorem SelfModel.dep_own_self (M : SelfModel n 𝒳) (L : 𝒳 → 𝒬 → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) {b : 𝒳} (hb : M.rank b = n)
    {a : 𝒳} (ha : M.Emp a) : M.D a (M.alpha a) ∧ M.rank a < M.rank (M.alpha a) := by
  have hab := M.alpha_eq_top L h7 h8 h9 hb ha
  obtain ⟨hpos, hlt⟩ := M.emp_rank a ha
  refine ⟨?_, ?_⟩
  · rw [hab]; exact (M.dep_brahman_iff L h9 h7 hb a).mpr ⟨hpos, hlt⟩
  · rw [hab, hb]; exact hlt

/-! ## Def 29 + Theorem 9 — characterisation of non-duality

An ontology-with-true-Self is **non-dual** (*Advaita*) iff there is exactly one
independent entity and the true Self of every individual is it. Theorem 9: this is
equivalent to the *existence* of a limiting-qualification function satisfying
Axioms 7–9 — i.e. the *upādhi* axioms exactly capture non-duality. -/

/-- **Paper Def 29** (Non-duality): `|𝒳_J| = 1` and `α(𝒜) = 𝒳_J`. -/
def SelfModel.NonDual (M : SelfModel n 𝒳) : Prop :=
  (∃ x, M.J x ∧ ∀ y, M.J y → y = x) ∧ (∀ x, (∃ a, M.Emp a ∧ M.alpha a = x) ↔ M.J x)

/-- **Paper Theorem 9** (Characterisation of non-duality): given a nonempty set of
limiting qualifications, an ontology is non-dual **iff** some limiting-qualification
function satisfies Axioms 7, 8, and 9. -/
theorem SelfModel.nonDual_iff (M : SelfModel n 𝒳) (q₀ : 𝒬) :
    M.NonDual ↔ ∃ L : 𝒳 → 𝒬 → Prop, M.Ax7 L ∧ M.Ax8 L ∧ M.Ax9 L := by
  constructor
  · -- Non-dual ⟹ construct L (Eq 105): `L x = ∅` iff `x = b`, else all of `𝒬`.
    rintro ⟨⟨b, hJb, hbuniq⟩, himg⟩
    have hbn : M.rank b = n := (M.J_iff_top b).mp hJb
    refine ⟨fun x _ => x ≠ b, ?_, ?_, ?_⟩
    · -- Ax7: rank x = n ⟹ x = b
      intro x hx q hxb
      exact hxb (hbuniq x ((M.J_iff_top x).mpr hx))
    · -- Ax8: α(a) is independent (image = 𝒳_J), hence = b
      intro a ha q hab
      exact hab (hbuniq _ ((himg (M.alpha a)).mp ⟨a, ha, rfl⟩))
    · -- Ax9: of two distinct entities, at least one is ≠ b
      intro x y _ _ hxy
      rcases Classical.em (x = b) with hx | hx
      · exact ⟨q₀, Or.inr fun hyb => hxy (hx.trans hyb.symm)⟩
      · exact ⟨q₀, Or.inl hx⟩
  · -- ∃ L with Axioms 7–9 ⟹ non-dual
    rintro ⟨L, h7, h8, h9⟩
    obtain ⟨b, hb⟩ := M.exists_top
    refine ⟨⟨b, (M.J_iff_top b).mpr hb, ?_⟩, ?_⟩
    · intro y hy
      exact M.top_unique L h9 h7 ((M.J_iff_top y).mp hy) hb
    · intro x
      constructor
      · rintro ⟨a, ha, hax⟩
        rw [M.J_iff_top, ← hax]
        rw [M.alpha_eq_top L h7 h8 h9 hb ha]; exact hb
      · intro hJx
        obtain ⟨a, ha⟩ := M.emp_ne
        exact ⟨a, ha, by
          rw [M.alpha_eq_top L h7 h8 h9 hb ha, ← M.top_unique L h9 h7 hb ((M.J_iff_top x).mp hJx)]⟩

end NonDuality
end Vedanta
