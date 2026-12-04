import CountableNondeterminism.ExecTree.Membership
import CountableNondeterminism.ExecTree.Monad

/-!
# Membership and the monad structure

The outcomes of `pure a` are exactly `a`, and the outcomes of `H.bind f` are the outcomes
of `f a` for the outcomes `a` of `H`.
-/

namespace ExecTree
variable {α β : Type*}

@[simp]
theorem mem_pure {a x : α} : x ∈ ExecTree.pure a ↔ x = a := by
  constructor
  · rintro ⟨l, hl⟩
    exact (pure_out_eq_coe_iff.1 hl).2.symm
  · rintro rfl
    exact ⟨[], pure_out_eq_coe_iff.2 ⟨rfl, rfl⟩⟩

@[simp]
theorem mem_bind {H : ExecTree α} {f : α → ExecTree β} {x : β} :
    x ∈ H.bind f ↔ ∃ a ∈ H, x ∈ f a := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨g, s, l', -, hg, hl'⟩ := bind_out_eq_coe_iff.1 hl
    exact ⟨s, ⟨g, hg⟩, ⟨l', hl'⟩⟩
  · rintro ⟨a, ⟨g, hg⟩, ⟨l', hl'⟩⟩
    exact ⟨g ++ l', bind_out_eq_coe_iff.2 ⟨g, a, l', rfl, hg, hl'⟩⟩

end ExecTree
