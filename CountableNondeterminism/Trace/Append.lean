import CountableNondeterminism.Trace.Basic

/-!
# Grafting traces

`Trace.append g k` continues the finite path `g` with the trace `k`. It is used to define
sequential composition (`ExecTree.bind`): a finished path is extended by a path of the
continuation.
-/

namespace Trace

/-- Continue the finite path `g` with the trace `k`. -/
def append (g : List ℕ) : Trace → Trace
  | fin l => fin (g ++ l)
  | inf f => inf fun i => if h : i < g.length then g[i] else f (i - g.length)

@[simp] theorem append_fin (g l : List ℕ) : append g (fin l) = fin (g ++ l) := rfl

@[simp] theorem append_nil (k : Trace) : append [] k = k := by
  cases k with
  | fin l => simp only [append_fin, List.nil_append]
  | inf f => simp only [append, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]

theorem append_append (g g' : List ℕ) (k : Trace) :
    append g (append g' k) = append (g ++ g') k := by
  cases k with
  | fin l => simp only [append_fin, List.append_assoc]
  | inf f =>
    simp only [append, inf.injEq]
    funext i
    by_cases h₁ : i < g.length
    · simp only [h₁, ↓reduceDIte, List.length_append, show i < g.length + g'.length by omega,
        List.getElem_append_left]
    · by_cases h₂ : i < g.length + g'.length
      · simp only [h₁, ↓reduceDIte, show i - g.length < g'.length by omega, List.length_append,
          h₂, List.getElem_append]
      · simp only [h₁, ↓reduceDIte, show ¬i - g.length < g'.length by omega, List.length_append,
          h₂, Nat.sub_add_eq]

theorem fin_le_append (g : List ℕ) (k : Trace) : fin g ≤ append g k := by
  cases k with
  | fin l => exact List.prefix_append g l
  | inf f => exact fin_le_inf.2 (eq_take_iff.2 fun i hi => by simp only [hi, ↓reduceDIte])

theorem append_le_append_iff {g : List ℕ} {k k' : Trace} :
    append g k ≤ append g k' ↔ k ≤ k' := by
  match k, k' with
  | fin l, fin l' => simp only [append_fin, fin_le_fin, List.prefix_append_right_inj]
  | inf f, fin l' => simp only [append, not_inf_le_fin]
  | inf f, inf f' =>
    simp only [append, inf_le_inf]
    constructor
    · intro h
      funext i
      have := congrFun h (i + g.length)
      simpa only [show ¬i + g.length < g.length by omega, ↓reduceDIte, Nat.add_sub_cancel]
        using this
    · rintro rfl; rfl
  | fin l, inf f' =>
    simp only [append, fin_le_inf, eq_take_iff]
    constructor
    · intro h i hi
      have := h (g.length + i) (by simp only [List.length_append, Nat.add_lt_add_iff_left]; omega)
      simpa only [Nat.le_add_right, List.getElem_append_right, Nat.add_sub_cancel_left,
        show ¬g.length + i < g.length by omega, ↓reduceDIte] using this
    · intro h i hi
      by_cases hg : i < g.length
      · simp only [hg, List.getElem_append_left, ↓reduceDIte]
      · have := h (i - g.length) (by simp only [List.length_append] at hi; omega)
        simp only [List.getElem_append, hg, ↓reduceDIte, this]

theorem append_injective (g : List ℕ) : Function.Injective (append g) :=
  fun _ _ h => le_antisymm (append_le_append_iff.1 h.le) (append_le_append_iff.1 h.ge)

theorem eq_append_of_fin_le {g : List ℕ} {h : Trace} (hg : fin g ≤ h) :
    ∃ k, h = append g k := by
  cases h with
  | fin l =>
    obtain ⟨l', rfl⟩ := fin_le_fin.1 hg
    exact ⟨fin l', rfl⟩
  | inf f =>
    refine ⟨inf fun i => f (i + g.length), ?_⟩
    simp only [append, inf.injEq]
    funext i
    by_cases hi : i < g.length
    · simp only [hi, ↓reduceDIte, eq_take_iff.1 (fin_le_inf.1 hg) i hi]
    · simp only [hi, ↓reduceDIte, Nat.sub_add_cancel (Nat.le_of_not_lt hi)]

theorem append_eq_fin_iff {g l : List ℕ} {k : Trace} :
    append g k = fin l ↔ ∃ l', k = fin l' ∧ l = g ++ l' := by
  cases k with
  | fin l' => simp only [append_fin, eq_comm, fin.injEq, exists_eq_left']
  | inf f => simp only [append, reduceCtorEq, false_and, exists_const]

end Trace
