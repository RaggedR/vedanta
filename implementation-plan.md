# Vedānta-in-Lean — Implementation Plan & Handover Contract

Formalising **Benyamin Ghojogh, "An Epistemic Logic of Reality, Illusion, and
Self-Knowledge Inspired by Advaita Vedānta in Hindu Philosophy"** (arXiv
2612.47808v1, 91 pp.) in Lean 4.

The paper's PDF is in this directory:
`ghojogh-advaita-vedanta-epistemic-logic--arXiv-2612.47808.pdf`.

---

## ⚠ HANDOVER CHAIN — READ THIS FIRST

This project is built across many sessions ("instances"), **one phase at a
time**, each ending in a *compiling, `sorry`-free, committed* increment. If you
are an instance picking this up:

1. Read this whole file once.
2. Read the latest `handover/phase-<N>.md` — that is where the baton is.
3. Read the **FAITHFULNESS.md** log (divergences between paper and formalisation).
4. Do the **next unchecked phase** in the table below. Do not skip ahead.
5. End your phase by: `lake build` green, no `sorry`, commit, and write
   `handover/phase-<N>.md` (what you did, what's next, any snags).
6. Sub-agents: start every sub-agent prompt with
   `"First, read ~/.claude/AGENT.md for instructions."`
7. Git identity is `langer.robin@gmail.com` (global config supplies it — never
   pass `-c user.email`). The global pre-commit hook enforces this.

**One idea per phase. Compiling and honest beats fast and `sorry`-ridden.**

---

## 1. Why this paper, why Lean

The mathematics is deliberately **elementary and self-contained** — the author's
own words: "relatively elementary mathematical tools, including set theory,
functions, relations, and propositional logic." No deep theory is imported. That
makes the whole 91-page edifice tractable in Lean; the constraint is **effort,
not possibility** (≈19 theorems + ~12 propositions/corollaries/examples).

Lean is the **ideal auditor for a philomatics paper.** The author's stated goal
is "to distinguish what follows from the assumptions from what requires
additional assumptions." That is *exactly* what the kernel checks. Formalising
verifies his central methodological claim, pins every axiom, and catches any
hypothesis smuggled in prose. The payoff is a clean depth-reduction: install the
definitions once, and each theorem falls in a line.

The whole structure: a finite ontological **rank** function `ρ : 𝒳 → {0,…,n}`, a
**dependence relation** `D ⊆ 𝒳 × 𝒳`, four axioms, and a small propositional
**epistemic logic** with **two modes of cognition** (conceptual acceptance vs
direct realization) layered on top. From these: existence/uniqueness of **Brahman**
(the unique ontologically-independent top), the identity **Ātman = Brahman**, a
mathematical **Māyā** and **Mokṣa**, stability of liberation under truthful
revision, and — the capstone — the **inexpressibility** of the self-identity in
the ontological language (a formal *neti-neti*: complete structural knowledge of
reality can be insufficient for self-realization).

---

## 2. Methodology decisions

- **Lean 4 + Mathlib** (default). The finite-order / `Finset` / `max`-over-finite
  machinery is free, which matters in §3–4 and §8. The alternative — a near
  Mathlib-free build in the spirit of `~/git/lascoux/lean-notes` — is viable for
  §3–6 but costs reinvention; **Phase 0 confirms this choice with Robin before
  committing the toolchain.**
- **`sorry`-free at every phase boundary.** A phase may leave later phases
  unstarted, never leave its own results unproved. If something resists, shrink
  the phase, don't fake it. (Three-strike rule: three genuine failed approaches →
  stop, write it up in the phase note, ask Robin.)
- **Faithfulness over convenience.** See §4. Formalising philosophy has a unique
  failure mode: proving a theorem about a *convenient* model instead of the
  author's. Every modeling choice Lean forces that the paper left implicit goes
  in `FAITHFULNESS.md`.
- **Build discipline.** Use the `lean-build` skill to check locally before
  pushing. One `namespace Vedanta`, one concept per file, files named by section.
- **Confidence numbers are honest estimates**, carried from the planning read.

---

## 3. Proposed file layout

```
vedanta/
  implementation-plan.md          ← this file (the contract)
  README.md                       ← short orientation
  FAITHFULNESS.md                 ← running log of paper↔Lean divergences
  ghojogh-...-2612.47808.pdf      ← the source
  lakefile.toml / lean-toolchain  ← Phase 0
  Vedanta/
    Ontology/Ranks.lean           ← §3   (Phase 1)
    Ontology/Dependence.lean      ← §4   (Phase 2)
    Epistemic/Language.lean       ← §5.3 (Phase 3)
    Epistemic/Cognition.lean      ← §5.5–5.7 (Phase 4)
    NonDuality/Identity.lean      ← §6   (Phase 5)
    Maya/Liberation.lean          ← §7   (Phase 6)
    Revision/Stability.lean       ← §8   (Phase 7)
    Expressiveness/Inexpressible.lean ← §9 (Phase 8, capstone)
  handover/phase-<N>.md           ← one per completed phase
```

---

## 4. Faithfulness discipline (the distinctive rule)

The theorems are theorems **about the author's axioms**, not about Brahman. Our
job is to formalise *his* axioms exactly, then let Lean confirm the consequences
really follow. Therefore:

- Transcribe each Definition / Axiom with its paper number in a doc-comment:
  `/-- Paper Def 5 (Ontological dependence). -/`.
- Where Lean forces a choice the paper leaves informal (e.g. whether `𝒳` is a
  `Fintype`; how "possible ontologies" are quantified; the exact object language
  of §5.3), **record the choice and its justification in `FAITHFULNESS.md`** and
  flag it in the phase note. These are the interesting findings, not nuisances.
- If a paper proof uses a step the Lean won't grant, that is a *result*: either
  we found a gap, or an implicit hypothesis. Log it. Do **not** paper over it.
- Keep the Lean statement's hypotheses in **exact correspondence** with the
  paper's axioms in force at that theorem — no silent strengthening.

---

## 5. Phase plan

Confidence = my planning-read estimate that the phase goes through cleanly.

| Phase | Section | Content | Conf. | Status |
|------|---------|---------|-------|--------|
| 0 | — | Scaffold: `lake` (Mathlib-free), toolchain v4.37.1, `git init` + first commit, public `RaggedR/vedanta`, `README`, `FAITHFULNESS.md`, decisions recorded (§9). | 95% | ☑ 2027-01-01 |
| 1 | §3 | `ℛ_n`, `ρ`, `Eᵢ` (Def 1–3), monotonicity (Prop 1), reality sets `𝒳ᵢ` (Def 4), nestedness (Prop 2), **rank ⇄ nested-sets bijection (Thm 1)**; Example 6–8 model. | 90% | ☑ 2027-01-01 |
| 2 | §4 | Dependence `D` (Def 5); **Axioms 1–4**; Prop 3 (strict partial order); existence of ultimate reality (Thm 2) + ultimate ground (Cor 2) via one `climb` engine; independence ≡ ultimate reality (Thm 3); Cor 3; Example 9. | 85% | ☑ 2027-01-01 |
| 3 | §5.1–5.4 | `EpistemicModel` (Def 9, `ρ̂`); error `δ` / ignorance; Prop 5; object **Language** (`Form`, `eval`, `v`/`v̂_s`); **Thm 5** (ontological ⟺ logical correctness) + Cor 4. Thm 4 (magnitude sum) out of scope. | 75% | ☑ 2027-01-01 |
| 4 | §5.5–5.7 | Possible ontologies (`Onto`) + extended lang `ℒ_{ρ,D}`; `CognitionModel` (𝒫_ℓ, Axioms 5–6); **K** (box modality); Prop 6; Prop 7 (realization factive); **Prop 8** (incl/consistency/preservation/distribution); Thm 6 sufficiency. Thm 6 necessity (χ_ω, Fintype) out of scope. | 70% | ☑ 2027-01-01 |
| 5 | §6 | `SelfModel` (Def 24–25); limiting qualifications + Axioms 7–9; indiscernible_unique (Eq 93); **uniqueness of Brahman (Thm 7)**; **Ātman = Brahman (Thm 8)**; Cor 5–8; **non-duality nec&suff (Thm 9)** incl. the Eq-105 construction. Example 16 (motivation) noted, not built. | 80% | ☑ 2027-01-01 — **SUMMIT REACHED** |
| 6 | §7 | Projection/concealment; superimposition; **Māyā (Thm 10)** & **liberation (Thm 11)**; conceptual acceptance necessary-not-sufficient (Prop 11); Māyā eliminable w/o changing actual ontology (Prop 12). | 70% | ☑ 2027-01-01 — positive line + Eq 114; Prop 11 non-suff / §7.5 Prop 12 witness-models scoped (F6.5) |
| 7 | §8 | Epistemic revision & sublation; preservation of established knowledge (Thm 12); **stability of liberation under truthful revisions (Thm 13)**; attainability nec&suff (Thm 14); **min revisions = min set cover (Thm 15)**. | 65% | ☑ 2027-01-01 — all of Thm 12–15 + Prop 13/Cor 11–12; F7.4 finding (stability is axiom-free, needs no truthfulness); F7.6 set-cover verdict = cute-not-deep |
| 8 | §9 | Expressiveness of the ontological language; **inexpressibility of Ātman=Brahman (Thm 16)** — the capstone; epistemic indistinguishability (Thm 17); ontological knowledge insufficient (Thm 18 / Cor 14); attainability via distinguishability (Thm 19); independence-as-bridge (Cor 17). | 60% | ☑ 2027-01-01 — **JEWEL REACHED**: Lemma 1, Thm 16 (neti-neti, propext-only), Cor 13, Thm 17, Thm 18, Cor 14, Thm 20 (+ Cor 16/17 content). Thm 19/Cor 15 arbitrary-L generalisation scoped (F8.6) |

Dependency order is strict: 0→1→2→3→4→5→6→7→8. §5 (epistemic layer) must land
before §6–9, which all lean on cognition / possible ontologies.

**Scope reopened (Robin, 2027-01-01): the target is now the §9 jewel.** The chain
stopped at Phase 5 (§6) by decision §9.4, then reopened to push through §7–§9 to
the formal *neti-neti* (Thm 16). Phase 6 (§7) is landed; Phases 7–8 (§8–§9) are
the remaining climb.

---

## 6. Theorem inventory (the map)

Read the **full statement in the PDF** before formalising each — the lines below
are the target, paraphrased from the paper's own contributions list and the
sections already read (§3–4 read in full; §5–9 from the contributions list +
ToC, so treat those statements as provisional until you read them).

**§3 Hierarchical ontology** — Def 1 (hierarchy `ℛ_n={0,…,n}`), Def 2 (rank `ρ`),
Def 3 (existence `Eᵢ(x) ⟺ ρ(x)≥i`, `i∈{1,…,n}`), Prop 1 (monotonicity
`Eⱼ⟹Eᵢ` for `i≤j`), Def 4 (reality sets `𝒳ᵢ={x:ρ(x)≥i}`, `𝒳₀=𝒳`), Prop 2
(nestedness `𝒳_n⊆…⊆𝒳₀`), **Thm 1** (rank functions ⇄ nested-set sequences;
`ρ(x)=max{i:x∈𝒳ᵢ}`).

**§4 Dependence** — Def 5 (`D⊆𝒳×𝒳`, "x depends on y", "y is a ground of x"),
Axiom 1 (∃ positive reality: `𝒳₁≠∅`), Axiom 2 (`D(x,y)⟹0<ρ(x)<ρ(y)`), Axiom 3
(transitivity of `D`), Axiom 4 (independence; read §4.4), **Thm 2** (existence of
ultimate reality), **Thm 3** (independence ≡ ultimate reality), Example 9
(existence without uniqueness).

**§5 Epistemic logic** — attributed rank `ρ̂` and ontological error (§5.1–5.2);
Language syntax+semantics, actual vs attributed truth (§5.3); characterization of
ignorance (§5.4); possible ontologies, truth-in-a-possible-ontology, epistemic
possibility sets (§5.5); two modes of cognition, knowledge operator `K`,
attributed-rank ↔ conceptual-acceptance link (§5.6); factivity, inclusion &
consistency of cognition, nec&suff for factivity (§5.7).

**§6 Non-duality** — true-Self function & limiting qualifications (§6.1–6.2);
indiscernibility⟹identity (§6.3); **Thm 7** (uniqueness of Brahman under added
assumptions); **Thm 8** (Ātman = Brahman); **Thm 9** (nec&suff for non-duality);
Example 16 (uniqueness alone insufficient for the identity).

**§7 Māyā & liberation** — projection, concealment, superimposition (§7.1–7.2);
**Thm 10** (characterization of Māyā); **Thm 11** (characterization of
liberation); **Prop 11** (conceptual acceptance necessary but not sufficient);
**Prop 12** (Māyā eliminable without changing the actual ontology).

**§8 Revision & attainability** — revision rule & sublation (§8.1); **Thm 12**
(preservation of established knowledge); **Thm 13** (stability of liberation under
truthful revisions); **Thm 14** (nec&suff for attainability in finite models);
**Thm 15** (min number of revisions = minimum set cover).

**§9 Expressiveness** — **Thm 16** (inexpressibility of Ātman=Brahman in the
ontological-rank+dependence language over the class of possible ontologies — the
jewel); **Thm 17** (epistemic indistinguishability characterization); **Thm 18**
(complete ontological knowledge insufficient for liberation) + **Cor 14** (the
intro question answered negatively); **Thm 19** (attainability via epistemic
distinguishability); **Cor 17** (if the Self is known ontologically independent,
knowing Brahman is the unique independent entity is nec&suff for liberation).

---

## 7. Risk register

- **§9 inexpressibility (Thm 16)** — highest risk & highest value. Needs the
  restricted language, a definability/expressibility notion, and an invariance
  argument: two possible ontologies agreeing on every ontological-language
  formula yet differing on the self-identity (an isomorphism of the structure
  that does not fix the Self). Finite and elementary, so bounded — but it is a
  genuine *metatheorem about the logic*, and may want a small bespoke model
  theory rather than Mathlib. Budget it as its own phase; consider a spike early.
- **§5 object language** — Mathlib's modal-logic support is thin. We build the
  propositional syntax + two-valued semantics ourselves (an `inductive Form` and
  a recursive `eval`). Standard, but decide the signature carefully in Phase 3 —
  §6–9 all depend on it, so a bad language design is expensive to unwind.
- **§8 set-cover reduction (Thm 15)** — define minimum set cover and prove the
  reduction. Fiddly; check whether the structure is *forced* by the content or an
  encoding artifact (noted during planning as "possibly cute, not deep") and
  record the verdict in `FAITHFULNESS.md`.
- **Finiteness** — the paper works over finite ontologies in the key results.
  Decide in Phase 1 whether `𝒳` is globally `[Fintype]` or finiteness is a
  per-theorem hypothesis. Log it.

---

## 8. Handoff protocol

Each `handover/phase-<N>.md` contains, briefly:
1. What was formalised (files, the Lean names of the Defs/Axioms/Thms done).
2. Any `FAITHFULNESS.md` entries added this phase.
3. Snags / deviations / anything the next instance must know.
4. The next phase and its first concrete step.

Keep it short and true. A handover worth re-reading is the whole point of the
chain — the next instance is a stranger with your goals and none of your memory.

---

## 9. Decisions (resolved with Robin, Phase 0 — 2027-01-01)

All four open questions are settled. This section is now the standing contract,
not a question list.

1. **Toolchain → near-Mathlib-free (Lean core only).** No registry dependency.
   Every finite-set / order fact is in Lean core or proved in-tree. Logged as
   F0.1 in `FAITHFULNESS.md`. (This fits the scope below: the phases that would
   have wanted Mathlib — §8 set-cover, §9 inexpressibility — are out of scope.)
2. **Repo → public `RaggedR/vedanta`**, from the first commit.
3. **Review loop → solo chain + `lean-review` skill at each phase boundary.**
   No second-model adversarial pass. Run `lean-review` before committing a phase.
4. **Scope → stop at §6 (Ātman = Brahman).** Build Phases 0–5 (§3, §4, §5.1–5.7,
   §6). §7 Māyā (Phase 6) and §8–§9 are **deferred**; resume from the phase table
   only if Robin asks after the §6 summit. Logged as F0.2.

---

*Written at planning time by the instance that read pp. 1–20 in full and the
contributions list. §3–4 statements are verified against the PDF; §5–9 are from
the paper's own contributions summary and should be re-checked against the full
sections as each phase is reached. Plant the carob.*
