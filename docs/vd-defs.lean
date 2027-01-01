-- ========================================
--  PART II.  DEFINITIONS
--
--  Structures and inductives are shown in full (they ARE the interface). Plain
--  `def`s are shown as their signature, body elided `:= …`. Paper numbers in the
--  doc-comments; `X` = the universe of entities, `n` = the top rank.
-- ========================================

-- ---------- §3  Hierarchical ontology ----------

/-- **Def 2** Ontological rank function `ρ : X → ℛ_n` (`ℛ_n = {0,…,n}` inlined as
    the bound). -/
structure RankFun (n : Nat) (X : Type u) where
  rank : X → Nat
  rank_le : ∀ x, rank x ≤ n

/-- **Def 3** Rank-dependent existence `Eᵢ(x) ⟺ ρ(x) ≥ i`. -/
abbrev RankFun.E (R : RankFun n X) (i : Nat) (x : X) : Prop := i ≤ R.rank x

/-- **Def 4** Reality set `Xᵢ = {x | Eᵢ(x)}` (by its membership predicate). -/
abbrev RankFun.realitySet (R : RankFun n X) (i : Nat) (x : X) : Prop := R.E i x

/-- A nested family of reality sets `Xₙ ⊆ … ⊆ X₀ = X` (the other side of Thm 1). -/
structure NestedFam (n : Nat) (X : Type u) where
  mem : Nat → X → Prop
  nested : ∀ i j (x : X), i ≤ j → mem j x → mem i x
  top : ∀ x, mem 0 x
  bdd : ∀ i (x : X), mem i x → i ≤ n

/-- A one-to-one correspondence (the Mathlib-free stand-in for `≃`). -/
structure Corr (A : Type u) (B : Type v) where
  fwd : A → B
  bwd : B → A
  bwd_fwd : ∀ a, bwd (fwd a) = a
  fwd_bwd : ∀ b, fwd (bwd b) = b

-- ---------- §4  Ontological dependence ----------

/-- **Def 5 + Axioms 1–4** Ontological model: a rank function with a dependence
    relation `D` ("x depends on / is grounded in y") and the four §4 axioms. -/
structure OntoModel (n : Nat) (X : Type u) extends RankFun n X where
  D : X → X → Prop
  ax_pos : ∃ x, 0 < rank x                                   -- Ax 1: positive reality exists
  ax_dep : ∀ x y, D x y → 0 < rank x ∧ rank x < rank y       -- Ax 2: dependence lowers rank
  ax_trans : ∀ x y z, D x y → D y z → D x z                  -- Ax 3: transitivity
  ax_ground : ∀ x, 0 < rank x → rank x < n → ∃ y, D x y      -- Ax 4: a ground exists

/-- **Def 7** Ontological independence `J(x) := E₁(x) ∧ ¬∃y, D(x,y)`. -/
abbrev OntoModel.J (M : OntoModel n X) (x : X) : Prop := 0 < M.rank x ∧ ¬ ∃ y, M.D x y

-- ---------- §5.1–5.4  Epistemic layer and object language ℒ_ρ ----------

/-- **Def 13** The object language `ℒ_ρ`: atoms `Eᵢ(x)`, closed under `¬,∧`. -/
inductive Form (X : Type u) : Type u where
  | atom : Nat → X → Form X
  | neg : Form X → Form X
  | conj : Form X → Form X → Form X

/-- **Def 14/15** Truth valuation of a formula under a rank assignment `r`
    (`v = eval ρ` actual, `v̂_s = eval ρ̂(s)` attributed). -/
def eval (r : X → Nat) : Form X → Bool := …

/-- **Def 9** Epistemic model: an `OntoModel` with a state space `S` and an
    attributed rank `ρ̂ : S → X → ℛ_n`. -/
structure EpistemicModel (n : Nat) (X : Type u) (S : Type v) extends OntoModel n X where
  rhoHat : S → X → Nat
  rhoHat_le : ∀ s x, rhoHat s x ≤ n

/-- **Def 10** Ontological error `δ(s,x) := ρ̂(s,x) − ρ(x)` (an `Int`). -/
def EpistemicModel.err (M : EpistemicModel n X S) (s : S) (x : X) : Int := …
/-- **Def 12** Attributed existence `Êᵢ(s,x) ⟺ ρ̂(s,x) ≥ i`. -/
def EpistemicModel.Ehat (M : EpistemicModel n X S) (s : S) (i : Nat) (x : X) : Prop := …
/-- **Def 11** Ontological ignorance: some entity's rank is misjudged. -/
def EpistemicModel.Ignorant (M : EpistemicModel n X S) (s : S) : Prop := …
/-- **Def 14/15** actual `v` and attributed `v̂_s` valuations. -/
def EpistemicModel.v (M : EpistemicModel n X S) : Form X → Bool := …
def EpistemicModel.vHat (M : EpistemicModel n X S) (s : S) : Form X → Bool := …

-- ---------- §5.5–5.7  Possible ontologies, extended language, cognition ----------

/-- **Def 16** Possible ontology `ω = (f, d)` (need NOT satisfy the §4 axioms). -/
structure Onto (n : Nat) (X : Type u) where
  f : X → Nat
  f_le : ∀ x, f x ≤ n
  d : X → X → Prop

/-- **Def 17** Extended language `ℒ_{ρ,D}`: existence AND dependence atoms. -/
inductive Formula (X : Type u) : Type u where
  | eatom : Nat → X → Formula X      -- Eᵢ(x)
  | datom : X → X → Formula X        -- D(x,y)
  | neg : Formula X → Formula X
  | conj : Formula X → Formula X → Formula X

/-- **Def 18** Prop-valued truth in a possible ontology `ω`. -/
def valu (ω : Onto n X) : Formula X → Prop := …

/-- **Def 19/20 + Axioms 5/6** Cognition model: possibility sets `P_ℓ(s)` for the
    two modes `ℓ ∈ {conceptual=false, realization=true}`, each nonempty, with
    reliability (ω\_\* ∈ P₁) and inclusion (P₀ ⊆ P₁). -/
structure CognitionModel (n : Nat) (X : Type u) (S : Type v) extends OntoModel n X where
  poss : Bool → S → Onto n X → Prop
  poss_ne : ∀ ℓ s, ∃ ω, poss ℓ s ω
  ax_reliable : ∀ s, poss true s ⟨rank, rank_le, D⟩
  ax_incl : ∀ s ω, poss false s ω → poss true s ω

/-- The actual ontology `ω\_\* = (ρ, D)`. -/
def CognitionModel.actualOnto (M : CognitionModel n X S) : Onto n X := …
/-- **Def 21** Knowledge operator: `s ⊨ K(φ;ℓ)` iff `φ` holds in every `ω ∈ P_ℓ(s)`. -/
def CognitionModel.K (M : CognitionModel n X S) (s : S) (ℓ : Bool) (φ : Formula X) : Prop := …

-- ---------- §6  Non-duality ----------

/-- **Def 24/25** Self-model: an `OntoModel` with empirical individuals `A` (`Emp`)
    and a true-Self function `α` (`alpha`). -/
structure SelfModel (n : Nat) (X : Type u) extends OntoModel n X where
  Emp : X → Prop
  emp_ne : ∃ a, Emp a
  emp_rank : ∀ a, Emp a → 0 < rank a ∧ rank a < n
  alpha : X → X
  alpha_pos : ∀ a, Emp a → 0 < rank (alpha a)

/-- **Def 27** `x` is unlimited iff it carries no limiting qualification (upādhi). -/
def Unlimited (L : X → Q → Prop) (x : X) : Prop := ∀ q, ¬ L x q
/-- **Axiom 7/8/9** every ultimate reality is unlimited / every true Self is
    unlimited / distinct positive-rank entities cannot both be unlimited. -/
def SelfModel.Ax7 (M : SelfModel n X) (L : X → Q → Prop) : Prop := …
def SelfModel.Ax8 (M : SelfModel n X) (L : X → Q → Prop) : Prop := …
def SelfModel.Ax9 (M : SelfModel n X) (L : X → Q → Prop) : Prop := …
/-- **Def 29** Non-duality: exactly one independent entity, and `α(A)` = it. -/
def SelfModel.NonDual (M : SelfModel n X) : Prop := …

-- ---------- §7  Māyā and liberation ----------

/-- **Eq 108** Extended ontology `ω = (f, d, h)`: a possible ontology with a
    possible true-Self function `h`. -/
structure EOnto (n : Nat) (X : Type u) extends Onto n X where
  h : X → X

/-- **Eq 107** Extended language `ℒ_{ρ,D,α}`: adds the atom `α(a)=x` (`salf`). -/
inductive EFormula (X : Type u) : Type u where
  | eatom : Nat → X → EFormula X
  | datom : X → X → EFormula X
  | salf : X → X → EFormula X        -- α(a) = x
  | neg : EFormula X → EFormula X
  | conj : EFormula X → EFormula X → EFormula X

/-- **Eq 110** Truth in an extended ontology. -/
def evalu (ω : EOnto n X) : EFormula X → Prop := …
/-- `ω` sees `x` as independent (positive rank, ground-free). -/
def EOnto.Indep (ω : EOnto n X) (x : X) : Prop := 0 < ω.f x ∧ ∀ y, ¬ ω.d x y

/-- **Eq 106** `J(x)`, **Eq 112** `Uᵦ`, **Eq 113** `Uₐ,ᵦ` as finite-conjunction
    formulas over the enumeration `elems`. -/
def Jf (elems : List X) (x : X) : EFormula X := …
def Ubf [DecidableEq X] (elems : List X) (b : X) : EFormula X := …
def Uabf [DecidableEq X] (elems : List X) (a b : X) : EFormula X := …

/-- **§7.1.1 model** a `SelfModel` + a complete enumeration (`elems`/`complete`,
    finiteness) + the §5 possibility layer over EXTENDED ontologies. -/
structure MayaModel (n : Nat) (X : Type u) (S : Type v) extends SelfModel n X where
  elems : List X
  complete : ∀ x, x ∈ elems
  poss : Bool → S → EOnto n X → Prop
  poss_ne : ∀ ℓ s, ∃ ω, poss ℓ s ω
  ax_reliable : ∀ s, poss true s ⟨⟨rank, rank_le, D⟩, alpha⟩
  ax_incl : ∀ s ω, poss false s ω → poss true s ω

def MayaModel.eActual (M : MayaModel n X S) : EOnto n X := …           -- ω\_\* = (ρ,D,α)
def MayaModel.K (M : MayaModel n X S) (s : S) (ℓ : Bool) (φ : EFormula X) : Prop := …
/-- **Def 30/31/32/33** projection, concealment, erroneous self-id, and Māyā. -/
def MayaModel.MP (M : MayaModel n X S) (s : S) : Prop := …
def MayaModel.MC [DecidableEq X] (M : MayaModel n X S) (s : S) (a b : X) : Prop := …
def MayaModel.MS (M : MayaModel n X S) (s : S) (a : X) : Prop := …
def MayaModel.Maya [DecidableEq X] (M : MayaModel n X S) (s : S) (a b : X) : Prop := …
/-- **Def 34/35** non-dual realization and liberation (= absence of Māyā). -/
def MayaModel.NR [DecidableEq X] (M : MayaModel n X S) (s : S) (a b : X) : Prop := …
def MayaModel.Lib [DecidableEq X] (M : MayaModel n X S) (s : S) (a b : X) : Prop := …

-- ---------- §8  Epistemic revision ----------

/-- A state IS its two possibility-set predicates `(P₀, P₁)`. -/
structure EpiState (n : Nat) (X : Type u) where
  P0 : EOnto n X → Prop
  P1 : EOnto n X → Prop

/-- The epistemic axioms at a state (∅ ≠ P₀ ⊆ P₁, ω\_\* ∈ P₁). -/
structure EpiState.Valid (e : EpiState n X) (ωstar : EOnto n X) : Prop where
  p0_ne : ∃ ω, e.P0 ω
  incl : ∀ ω, e.P0 ω → e.P1 ω
  reliable : e.P1 ωstar

/-- **Def 37** revision by `φ` (P₁ ↦ P₁ ∩ T(φ); P₀ the two-case rule); and over
    a finite sequence. -/
def EpiState.revise (e : EpiState n X) (φ : EFormula X) : EpiState n X := …
def EpiState.reviseList (e : EpiState n X) (φs : List (EFormula X)) : EpiState n X := …
/-- Knowledge in mode 1 (`P₁ ⊆ T(φ)`); at `φ = Uₐ,ᵦ` this IS liberation. -/
def EpiState.Knows (e : EpiState n X) (φ : EFormula X) : Prop := …
/-- **Eq 148** obstruction set; and "`φs` covers the obstructions" (set cover). -/
def EpiState.Obstr (e : EpiState n X) (U : EFormula X) (ω : EOnto n X) : Prop := …
def Covers (φs : List (EFormula X)) (Blist : List (EOnto n X)) : Prop := …
/-- The state of a `MayaModel` at `s` (the bridge §8 ↔ §7). -/
def ofMaya (M : MayaModel n X S) (s : S) : EpiState n X := …

-- ---------- §9  Expressiveness ----------

/-- The inclusion `ℒ_{ρ,D} ↪ ℒ_{ρ,D,α}`. -/
def embed : Formula X → EFormula X := …
/-- **Eq 155** the exact-rank formula `Rᵢ(x)` of `ℒ_{ρ,D}`. -/
def Rf (n i : Nat) (x : X) : Formula X := …
/-- **Def 40** `target` (of `ℒ_{ρ,D,α}`) is expressible in `ℒ_{ρ,D}`. -/
def Expressible (target : EFormula X) : Prop :=
  ∃ φ : Formula X, ∀ ω : EOnto n X, evalu ω (embed φ) ↔ evalu ω target
/-- **Def 41** `ω₁ ≡ ω₂` w.r.t. `ℒ_{ρ,D}` (agree on every restricted formula). -/
def Indist (ω₁ ω₂ : EOnto n X) : Prop :=
  ∀ φ : Formula X, evalu ω₁ (embed φ) ↔ evalu ω₂ (embed φ)
/-- **Eq 170** `Hₐ := ⋁_x (α(a)=x ∧ J(x))` -- "the Self is SOME independent entity". -/
def Haf (elems : List X) (a : X) : EFormula X := …
