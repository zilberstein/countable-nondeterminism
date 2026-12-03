import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.List.Infix

/-!
# Traces

A trace is a finite or infinite sequence of nondeterministic choices, each choice
given by its index in `ℕ`. This is Back's `Σ^ω` (*A continuous semantics for unbounded
nondeterminism*, TCS 1983, §4), with choice indices in place of states.

Traces are ordered by prefix. The main facts here:

* `Trace.instPartialOrder`: the prefix order;
* `Trace.le_total_of_le`: the prefixes of a trace are linearly ordered (Back's Lemma 3).
-/

/-- Back's `Σ^ω` over choice indices: finite or infinite choice sequences. -/
inductive Trace where
  | fin (l : List ℕ)
  | inf (f : ℕ → ℕ)

namespace Trace

/-- The first `n` choices of an infinite trace. -/
def take (f : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n => f i

@[simp] theorem length_take (f : ℕ → ℕ) (n : ℕ) : (take f n).length = n := by
  simp only [take, List.length_ofFn]

@[simp] theorem getElem_take (f : ℕ → ℕ) (n i : ℕ) (h : i < (take f n).length) :
    (take f n)[i] = f i := by
  simp only [take, List.getElem_ofFn]

theorem eq_take_iff {l : List ℕ} {f : ℕ → ℕ} :
    l = take f l.length ↔ ∀ i (h : i < l.length), l[i] = f i := by
  constructor
  · intro h i hi
    rw [List.getElem_of_eq h]
    simp only [getElem_take]
  · intro h
    exact List.ext_getElem (by simp only [length_take]) fun i h₁ _ => by simp only [h i h₁, getElem_take]

/-- Two prefixes of the same infinite sequence are ordered by length. -/
theorem prefix_of_eq_take {l l' : List ℕ} {f : ℕ → ℕ} (h : l = take f l.length)
    (h' : l' = take f l'.length) (hlen : l.length ≤ l'.length) : l <+: l' := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp only [List.length_take, hlen, Nat.min_eq_left]) fun i h₁ h₂ => ?_
  rw [eq_take_iff.1 h i h₁, List.getElem_take, eq_take_iff.1 h' i (by omega)]

theorem eq_take_of_prefix {l : List ℕ} {f : ℕ → ℕ} {n : ℕ} (h : l <+: take f n) :
    l = take f l.length :=
  eq_take_iff.2 fun i hi => by rw [h.getElem hi]; simp only [getElem_take]

theorem take_prefix_take (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : take f n <+: take f m :=
  prefix_of_eq_take (f := f) (by simp only [length_take]) (by simp only [length_take]) (by simpa only [length_take])

/-- Prefix order (Back's `≤` on `Σ^ω`). -/
protected def le : Trace → Trace → Prop
  | fin l, fin l' => l <+: l'
  | fin l, inf f  => l = take f l.length
  | inf _, fin _  => False
  | inf f, inf g  => f = g

instance : PartialOrder Trace where
  le := Trace.le
  le_refl
    | fin l => List.prefix_refl l
    | inf _ => rfl
  le_trans
    | fin _, fin _, fin _, h₁, h₂ => List.IsPrefix.trans h₁ h₂
    | fin _, fin _, inf _, h₁, h₂ => eq_take_of_prefix (h₂ ▸ h₁ : _ <+: take _ _)
    | fin _, inf _, inf _, h₁, h₂ => h₂ ▸ h₁
    | inf _, inf _, inf _, h₁, h₂ => h₁.trans h₂
    | fin _, inf _, fin _, _, h₂ => h₂.elim
    | inf _, fin _, _, h₁, _ => h₁.elim
    | inf _, inf _, fin _, _, h₂ => h₂.elim
  le_antisymm
    | fin _, fin _, h₁, h₂ => congrArg fin (h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le))
    | inf _, inf _, h₁, _ => congrArg inf h₁
    | fin _, inf _, _, h₂ => h₂.elim
    | inf _, fin _, h₁, _ => h₁.elim

@[simp] theorem fin_le_fin {l l' : List ℕ} : fin l ≤ fin l' ↔ l <+: l' := Iff.rfl
@[simp] theorem fin_le_inf {l : List ℕ} {f : ℕ → ℕ} : fin l ≤ inf f ↔ l = take f l.length :=
  Iff.rfl
@[simp] theorem not_inf_le_fin {l : List ℕ} {f : ℕ → ℕ} : ¬ inf f ≤ fin l := id
@[simp] theorem inf_le_inf {f g : ℕ → ℕ} : inf f ≤ inf g ↔ f = g := Iff.rfl

theorem nil_le (h : Trace) : fin [] ≤ h := by
  cases h with
  | fin l => exact List.nil_prefix
  | inf f => simp only [fin_le_inf, take, List.length_nil, List.ofFn_zero]

theorem take_le (f : ℕ → ℕ) (n : ℕ) : fin (take f n) ≤ inf f := by simp only [fin_le_inf, length_take]

theorem inf_le_iff {f : ℕ → ℕ} {h : Trace} : inf f ≤ h ↔ h = inf f := by
  cases h <;> simp only [not_inf_le_fin, reduceCtorEq, inf_le_inf, eq_comm, inf.injEq]

/-- Back's Lemma 3: the prefixes of a trace are linearly ordered. -/
theorem le_total_of_le {a b c : Trace} (ha : a ≤ c) (hb : b ≤ c) : a ≤ b ∨ b ≤ a := by
  match a, b, c, ha, hb with
  | fin _, fin _, fin _, ha, hb => exact List.prefix_or_prefix_of_prefix ha hb
  | fin l₁, fin l₂, inf _, ha, hb =>
    rcases le_total l₁.length l₂.length with h | h
    · exact Or.inl (prefix_of_eq_take ha hb h)
    · exact Or.inr (prefix_of_eq_take hb ha h)
  | inf _, _, inf _, ha, hb => exact Or.inr (inf_le_inf.1 ha ▸ hb)
  | fin _, inf _, inf _, ha, hb => exact Or.inl (inf_le_inf.1 hb ▸ ha)

/-- Two finite prefixes of a trace are ordered by length. -/
theorem fin_le_fin_of_le {l l' : List ℕ} {c : Trace} (h : fin l ≤ c) (h' : fin l' ≤ c)
    (hlen : l.length ≤ l'.length) : fin l ≤ fin l' := by
  rcases le_total_of_le h h' with h₁ | h₁
  · exact h₁
  · have : l' = l := (fin_le_fin.1 h₁).eq_of_length (le_antisymm (fin_le_fin.1 h₁).length_le hlen)
    subst this; exact le_rfl

end Trace
