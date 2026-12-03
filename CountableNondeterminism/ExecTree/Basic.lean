import CountableNondeterminism.Trace.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.WithBot

/-!
# Execution trees

`ExecTree σ` is the semantic domain: the execution tree of a nondeterministic program,
represented (following Back's `Paths(Σ)`, §4) by the set of its maximal paths, together
with a side map `out` giving the outcome of each finite path.

* A path is a `Trace` of choice indices.
* `out l = ↑s` means the path `l` is finished, in final state `s`; `out l = ⊥` means it is
  unfinished, which in a limit means nontermination.
* The set of paths is nonempty, flat (no path is a proper prefix of another) and closed
  (an infinite path that can be followed arbitrarily far is itself a path).

Execution trees are ordered by the Egli–Milner ordering built from `ExecTree.approx`:
unfinished paths may grow, finished and infinite paths are frozen. This file proves that
this is a partial order (Back's Lemma 11) with a bottom element; the ωCPO structure is in
`CountableNondeterminism.ExecTree.OmegaCPO`.
-/

open Trace

/-- Back's `Paths(Σ)` over choice indices. `traces` is the set of maximal
paths of the execution tree; `out` is the side map giving the outcome of each
finite trace: `↑s` = finished in state `s`, `⊥` = unfinished
(in a limit: nontermination). -/
@[ext] structure ExecTree (σ : Type*) where
  traces : Set Trace
  out : List ℕ → WithBot σ
  nonempty : traces.Nonempty
  /-- no trace is a proper prefix of another -/
  flat : ∀ h ∈ traces, ∀ h' ∈ traces, h ≤ h' → h = h'
  /-- an infinite path followed arbitrarily far is itself in the set -/
  closed : ∀ f : ℕ → ℕ, (∀ n, ∃ h ∈ traces, .fin (Trace.take f n) ≤ h) → .inf f ∈ traces
  /-- normalisation, so that `ExecTree` has extensional equality -/
  out_bot : ∀ l, Trace.fin l ∉ traces → out l = ⊥

namespace ExecTree
variable {σ : Type*}

/-- Back's `⊑` on `Σ^π`: how a trace of `H` may evolve into a trace of `H'`.
Unfinished traces may grow; finished and infinite ones are frozen. -/
def approx (H H' : ExecTree σ) : Trace → Trace → Prop
  | .inf f, h' => h' = .inf f
  | .fin l, h' => match H.out l with
    | ⊥      => .fin l ≤ h'
    | some s => h' = .fin l ∧ H'.out l = some s

section approx
variable {H H' H'' : ExecTree σ} {l : List ℕ} {f : ℕ → ℕ} {h h' h'' : Trace}

@[simp] theorem approx_inf : approx H H' (.inf f) h' ↔ h' = .inf f := Iff.rfl

theorem approx_fin_of_bot (hl : H.out l = ⊥) : approx H H' (.fin l) h' ↔ .fin l ≤ h' := by
  simp only [approx, hl]

theorem approx_fin_of_coe {s : σ} (hl : H.out l = s) :
    approx H H' (.fin l) h' ↔ h' = .fin l ∧ H'.out l = s := by
  simp only [approx, hl]; rfl

theorem approx_le : approx H H' h h' → h ≤ h' := by
  cases h with
  | inf f => intro e; rw [approx_inf.1 e]
  | fin l =>
    cases hl : H.out l with
    | bot => exact (approx_fin_of_bot hl).1
    | coe s => intro e; rw [((approx_fin_of_coe hl).1 e).1]

theorem approx_refl : approx H H h h := by
  cases h with
  | inf f => rfl
  | fin l =>
    cases hl : H.out l with
    | bot => exact (approx_fin_of_bot hl).2 le_rfl
    | coe s => exact (approx_fin_of_coe hl).2 ⟨rfl, hl⟩

theorem approx_trans (h₁ : approx H H' h h') (h₂ : approx H' H'' h' h'') :
    approx H H'' h h'' := by
  cases h with
  | inf f =>
    rw [approx_inf] at h₁ ⊢; subst h₁; exact approx_inf.1 h₂
  | fin l =>
    cases hl : H.out l with
    | bot => exact (approx_fin_of_bot hl).2 ((approx_fin_of_bot hl).1 h₁ |>.trans (approx_le h₂))
    | coe s =>
      obtain ⟨rfl, hl'⟩ := (approx_fin_of_coe hl).1 h₁
      exact (approx_fin_of_coe hl).2 ((approx_fin_of_coe hl').1 h₂)

end approx

/-- Egli–Milner ordering. -/
instance : LE (ExecTree σ) where
  le H H' := (∀ h ∈ H.traces, ∃ h' ∈ H'.traces, approx H H' h h') ∧
             (∀ h' ∈ H'.traces, ∃ h ∈ H.traces, approx H H' h h')

/-- Back's Lemma 11 (flatness is what gives antisymmetry). -/
instance : PartialOrder (ExecTree σ) where
  le_refl H := ⟨fun h hh => ⟨h, hh, approx_refl⟩, fun h hh => ⟨h, hh, approx_refl⟩⟩
  le_trans H H' H'' h₁ h₂ :=
    ⟨fun h hh =>
      let ⟨h', hh', a₁⟩ := h₁.1 h hh
      let ⟨h'', hh'', a₂⟩ := h₂.1 h' hh'
      ⟨h'', hh'', approx_trans a₁ a₂⟩,
     fun h'' hh'' =>
      let ⟨h', hh', a₂⟩ := h₂.2 h'' hh''
      let ⟨h, hh, a₁⟩ := h₁.2 h' hh'
      ⟨h, hh, approx_trans a₁ a₂⟩⟩
  le_antisymm H H' h₁ h₂ := by
    -- every trace of `H` is a trace of `H'`
    have sub : ∀ {H H' : ExecTree σ}, H ≤ H' → H' ≤ H → ∀ h ∈ H.traces, h ∈ H'.traces := by
      intro H H' h₁ h₂ h hh
      obtain ⟨h', hh', a₁⟩ := h₁.1 h hh
      obtain ⟨h'', hh'', a₂⟩ := h₂.1 h' hh'
      have e : h = h'' := H.flat h hh h'' hh'' ((approx_le a₁).trans (approx_le a₂))
      subst e
      rwa [le_antisymm (approx_le a₁) (approx_le a₂)]
    -- finished outcomes are preserved
    have out : ∀ {H H' : ExecTree σ}, H ≤ H' → H' ≤ H → ∀ l (s : σ), H.out l = s → H'.out l = s := by
      intro H H' h₁ h₂ l s hs
      have hl : Trace.fin l ∈ H.traces := by
        by_contra hl; rw [H.out_bot l hl] at hs; exact WithBot.bot_ne_coe hs
      obtain ⟨h', -, a⟩ := h₁.1 _ hl
      exact ((approx_fin_of_coe hs).1 a).2
    ext1
    · ext h; exact ⟨sub h₁ h₂ h, sub h₂ h₁ h⟩
    · funext l
      cases hl : H.out l with
      | coe s => exact (out h₁ h₂ l s hl).symm
      | bot =>
        cases hl' : H'.out l with
        | bot => rfl
        | coe s => rw [out h₂ h₁ l s hl'] at hl; exact absurd hl (WithBot.coe_ne_bot)

/-- The empty unfinished path. -/
instance : OrderBot (ExecTree σ) where
  bot :=
    { traces := {.fin []}
      out := fun _ => ⊥
      nonempty := ⟨_, rfl⟩
      flat := by rintro h rfl h' rfl -; rfl
      closed := fun f hf => by
        obtain ⟨h, rfl, hh⟩ := hf 1
        have := (fin_le_fin.1 hh).length_le
        simp only [length_take, List.length_nil, Nat.le_zero_eq, Nat.succ_ne_self] at this
      out_bot := fun _ _ => rfl }
  bot_le H := by
    refine ⟨?_, fun h' _ => ⟨_, rfl, (approx_fin_of_bot rfl).2 (nil_le h')⟩⟩
    rintro h rfl
    obtain ⟨h', hh'⟩ := H.nonempty
    exact ⟨h', hh', (approx_fin_of_bot rfl).2 (nil_le h')⟩

/-! ### Consequences of the ordering -/

section mono
variable {H H' : ExecTree σ} (hle : H ≤ H') {l : List ℕ} {f : ℕ → ℕ} {h : Trace}
include hle

/-- Prefixes of traces persist. -/
theorem exists_le_of_le (hh : h ∈ H.traces) (hl : .fin l ≤ h) :
    ∃ h' ∈ H'.traces, .fin l ≤ h' := by
  obtain ⟨h', hh', a⟩ := hle.1 h hh
  exact ⟨h', hh', hl.trans (approx_le a)⟩

/-- Finished traces persist. -/
theorem fin_mem_of_le {s : σ} (hl : .fin l ∈ H.traces) (hs : H.out l = s) :
    .fin l ∈ H'.traces ∧ H'.out l = s := by
  obtain ⟨h', hh', a⟩ := hle.1 _ hl
  obtain ⟨rfl, e⟩ := (approx_fin_of_coe hs).1 a
  exact ⟨hh', e⟩

/-- Infinite traces persist. -/
theorem inf_mem_of_le (hf : .inf f ∈ H.traces) : .inf f ∈ H'.traces := by
  obtain ⟨h', hh', a⟩ := hle.1 _ hf
  rwa [approx_inf.1 a] at hh'

end mono

end ExecTree
