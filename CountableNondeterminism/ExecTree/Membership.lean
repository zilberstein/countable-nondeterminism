import CountableNondeterminism.ExecTree.OmegaCPO
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CompleteLattice.Basic

/-!
# Membership in execution trees

`x ∈ H` means that `x` is a possible final state of `H`: some finite path of `H` is
finished with outcome `x`.

Membership is monotone in the Egli–Milner order (finished paths persist), it is empty for
`⊥`, and it commutes with least upper bounds of chains (`ExecTree.mem_ωSup`); together these
say that `(x ∈ ·)` is ω-Scott continuous (`ExecTree.ωScottContinuous_mem`).
-/

open OmegaCompletePartialOrder

namespace ExecTree
variable {α : Type*}

/-- `x ∈ H`: some finite path of `H` is finished with outcome `x`. -/
instance : Membership α (ExecTree α) where
  mem H x := ∃ l, Trace.fin l ∈ H.traces ∧ H.out l = x

variable {x : α} {H H' : ExecTree α}

theorem mem_def : x ∈ H ↔ ∃ l, Trace.fin l ∈ H.traces ∧ H.out l = x := Iff.rfl

/-- The path condition in `mem_def` is redundant, by `out_bot`. -/
theorem mem_iff_exists_out : x ∈ H ↔ ∃ l, H.out l = x := by
  refine ⟨fun ⟨l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨l, ?_, hl⟩⟩
  by_contra h
  rw [H.out_bot l h] at hl
  exact WithBot.bot_ne_coe hl

theorem not_mem_bot (x : α) : x ∉ (⊥ : ExecTree α) :=
  fun ⟨_, _, h⟩ => WithBot.bot_ne_coe h

/-- Membership is monotone: possible outcomes are never lost as a tree grows. -/
theorem mem_of_le (hle : H ≤ H') (hx : x ∈ H) : x ∈ H' := by
  obtain ⟨l, hl, hs⟩ := hx
  exact ⟨l, fin_mem_of_le hle hl hs⟩

theorem monotone_mem (x : α) : Monotone (x ∈ · : ExecTree α → Prop) :=
  fun _ _ hle => mem_of_le hle

/-- The outcomes of the limit of a chain are the outcomes of its elements. -/
theorem mem_ωSup {c : Chain (ExecTree α)} : x ∈ ωSup c ↔ ∃ i, x ∈ c i := by
  constructor
  · rintro ⟨l, -, hl⟩
    obtain ⟨i, hi, his⟩ := exists_of_limOut_eq_coe hl
    exact ⟨i, l, hi, his⟩
  · rintro ⟨i, hx⟩
    exact mem_of_le (le_ωSup c i) hx

/-- Membership is ω-Scott continuous. -/
theorem ωScottContinuous_mem (x : α) : ωScottContinuous (x ∈ · : ExecTree α → Prop) := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨monotone_mem x, fun c => ?_⟩
  apply propext
  rw [mem_ωSup]
  exact (iff_of_eq iSup_Prop_eq).symm

end ExecTree
