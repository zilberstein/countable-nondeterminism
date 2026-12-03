import CountableNondeterminism.ExecTree.Basic
import CountableNondeterminism.Trace.Append

/-!
# Execution trees form a monad

* `ExecTree.pure a` is the tree with a single path: the empty one, finished in `a`.
* `ExecTree.bind H f` is Back's composition (§5): each finished path `g` of `H` with
  outcome `s` is continued by the paths of `f s`; unfinished and infinite paths of `H` are
  kept as they are.

Flatness of `H` guarantees that every path has at most one finished prefix
(`ExecTree.finished_unique`), which makes the outcome map of `bind` well defined.
The monad laws are `ExecTree.pure_bind`, `ExecTree.bind_pure` and `ExecTree.bind_assoc`.
-/

open Trace

namespace ExecTree
variable {α β γ : Type*}

/-! ### Finished paths -/

section finished
variable {H : ExecTree α} {g g₁ g₂ l : List ℕ} {s s₁ s₂ : α} {h : Trace}

theorem fin_mem_of_out_eq_coe (hg : H.out g = s) : Trace.fin g ∈ H.traces := by
  by_contra hl
  rw [H.out_bot g hl] at hg
  exact WithBot.bot_ne_coe hg

theorem out_eq_bot_iff : H.out l = ⊥ ↔ ∀ s : α, H.out l ≠ s := by
  cases H.out l with
  | bot => simp only [ne_eq, WithBot.bot_ne_coe, not_false_eq_true, implies_true]
  | coe t => simp only [WithBot.coe_ne_bot, ne_eq, WithBot.coe_inj, forall_eq']

/-- A path of `H` above a finished path is that finished path. -/
theorem eq_of_finished_le (hg : H.out g = s) (hh : h ∈ H.traces) (hle : .fin g ≤ h) :
    h = .fin g :=
  (H.flat _ (fin_mem_of_out_eq_coe hg) h hh hle).symm

/-- A path of `H` below a finished path is that finished path. -/
theorem eq_of_le_finished (hg : H.out g = s) (hh : h ∈ H.traces) (hle : h ≤ .fin g) :
    h = .fin g :=
  H.flat h hh _ (fin_mem_of_out_eq_coe hg) hle

/-- Every trace has at most one finished prefix. -/
theorem finished_unique (h₁ : H.out g₁ = s₁) (h₂ : H.out g₂ = s₂)
    (hg₁ : .fin g₁ ≤ h) (hg₂ : .fin g₂ ≤ h) : g₁ = g₂ := by
  rcases le_total_of_le hg₁ hg₂ with hle | hle
  · exact (fin.inj (eq_of_finished_le h₁ (fin_mem_of_out_eq_coe h₂) hle)).symm
  · exact fin.inj (eq_of_finished_le h₂ (fin_mem_of_out_eq_coe h₁) hle)

end finished

/-! ### `pure` -/

/-- The tree with a single path: the empty one, finished in `a`. -/
protected def pure (a : α) : ExecTree α where
  traces := {.fin []}
  out l := if l = [] then a else ⊥
  nonempty := ⟨_, rfl⟩
  flat := by rintro h rfl h' rfl -; rfl
  closed f hf := by
    obtain ⟨h, rfl, hh⟩ := hf 1
    have := (fin_le_fin.1 hh).length_le
    simp only [length_take, List.length_nil, Nat.le_zero_eq, Nat.succ_ne_self] at this
  out_bot l hl := ite_eq_right fun e => hl (e ▸ rfl)

theorem pure_out_eq_coe_iff {a t : α} {l : List ℕ} :
    (ExecTree.pure a).out l = t ↔ l = [] ∧ a = t := by
  by_cases hl : l = [] <;>
    simp only [ExecTree.pure, hl, ↓reduceIte, WithBot.coe_inj, true_and, WithBot.bot_ne_coe,
      false_and]

/-! ### `bind` -/

section bind
variable (H : ExecTree α) (f : α → ExecTree β)

/-- The paths of `bind H f`: the unfinished and infinite paths of `H`, and every finished
path `g` of `H`, with outcome `s`, continued by a path of `f s`. -/
def bindTraces : Set Trace :=
  {h | (h ∈ H.traces ∧ ∀ l, h = .fin l → H.out l = ⊥) ∨
       ∃ g, ∃ s : α, ∃ k ∈ (f s).traces, H.out g = s ∧ h = append g k}

/-- The outcomes of `bind H f`: a path `g ++ l` with `g` finished in `H` with outcome `s`
has the outcome of `l` in `f s`. -/
noncomputable def bindOut (l : List ℕ) : WithBot β :=
  open Classical in
  if hl : ∃ g, ∃ s : α, g <+: l ∧ H.out g = s then
    (f (Classical.choose (Classical.choose_spec hl))).out (l.drop (Classical.choose hl).length)
  else ⊥

variable {H f}

theorem bindOut_append {g l : List ℕ} {s : α} (hg : H.out g = s) :
    bindOut H f (g ++ l) = (f s).out l := by
  have hl : ∃ g', ∃ s' : α, g' <+: g ++ l ∧ H.out g' = s' :=
    ⟨g, s, List.prefix_append g l, hg⟩
  rw [bindOut, dite_eq_left hl]
  obtain ⟨hpre, hout⟩ := Classical.choose_spec (Classical.choose_spec hl)
  have e := finished_unique hout hg (fin_le_fin.2 hpre) (fin_le_fin.2 (List.prefix_append g l))
  have e' : Classical.choose (Classical.choose_spec hl) = s :=
    WithBot.coe_injective ((hout.symm.trans (congrArg H.out e)).trans hg)
  rw [e', e, List.drop_left]

theorem bindOut_eq_coe_iff {l : List ℕ} {t : β} :
    bindOut H f l = t ↔
      ∃ g, ∃ s : α, ∃ l', l = g ++ l' ∧ H.out g = s ∧ (f s).out l' = t := by
  constructor
  · intro ht
    by_cases hl : ∃ g, ∃ s : α, g <+: l ∧ H.out g = s
    · obtain ⟨g, s, ⟨l', rfl⟩, hg⟩ := hl
      exact ⟨g, s, l', rfl, hg, (bindOut_append hg).symm.trans ht⟩
    · rw [bindOut, dite_eq_right hl] at ht
      exact absurd ht WithBot.bot_ne_coe
  · rintro ⟨g, s, l', rfl, hg, ht⟩
    rw [bindOut_append hg, ht]

theorem bindTraces_nonempty : (bindTraces H f).Nonempty := by
  obtain ⟨h, hh⟩ := H.nonempty
  by_cases hfin : ∃ g, ∃ s : α, h = .fin g ∧ H.out g = s
  · obtain ⟨g, s, rfl, hg⟩ := hfin
    obtain ⟨k, hk⟩ := (f s).nonempty
    exact ⟨_, Or.inr ⟨g, s, k, hk, hg, rfl⟩⟩
  · refine ⟨h, Or.inl ⟨hh, fun l e => out_eq_bot_iff.2 fun s hs => hfin ⟨l, s, e, hs⟩⟩⟩

theorem bindTraces_flat :
    ∀ h₁ ∈ bindTraces H f, ∀ h₂ ∈ bindTraces H f, h₁ ≤ h₂ → h₁ = h₂ := by
  rintro h₁ (⟨hh₁, hu₁⟩ | ⟨g₁, s₁, k₁, hk₁, hg₁, rfl⟩)
    h₂ (⟨hh₂, hu₂⟩ | ⟨g₂, s₂, k₂, hk₂, hg₂, rfl⟩) hle
  · exact H.flat _ hh₁ _ hh₂ hle
  · -- an unfinished path of `H` lies below a finished one
    exfalso
    have e : h₁ = .fin g₂ := by
      rcases le_total_of_le hle (fin_le_append g₂ k₂) with h | h
      · exact eq_of_le_finished hg₂ hh₁ h
      · exact eq_of_finished_le hg₂ hh₁ h
    rw [hu₁ g₂ e] at hg₂
    exact WithBot.bot_ne_coe hg₂
  · -- a finished path of `H` lies below an unfinished one
    exfalso
    have e := eq_of_finished_le hg₁ hh₂ ((fin_le_append g₁ k₁).trans hle)
    rw [hu₂ g₁ e] at hg₁
    exact WithBot.bot_ne_coe hg₁
  · obtain rfl :=
      finished_unique hg₁ hg₂ ((fin_le_append g₁ k₁).trans hle) (fin_le_append g₂ k₂)
    obtain rfl : s₁ = s₂ := WithBot.coe_injective (hg₁.symm.trans hg₂)
    rw [(f s₁).flat _ hk₁ _ hk₂ (append_le_append_iff.1 hle)]

theorem bindTraces_closed (F : ℕ → ℕ)
    (hF : ∀ n, ∃ h ∈ bindTraces H f, .fin (take F n) ≤ h) : .inf F ∈ bindTraces H f := by
  have hF' : ∀ l, .fin l ≤ inf F → ∃ h ∈ bindTraces H f, .fin l ≤ h := fun l hl => by
    rw [fin_le_inf.1 hl]
    exact hF _
  by_cases hfin : ∃ g, ∃ s : α, H.out g = s ∧ .fin g ≤ inf F
  · -- the infinite path passes through a finished path `g` of `H`
    obtain ⟨g, s, hg, hgF⟩ := hfin
    obtain ⟨k, hk⟩ := eq_append_of_fin_le hgF
    cases k with
    | fin _ => exact absurd hk (by simp only [append_fin, reduceCtorEq, not_false_eq_true])
    | inf F' =>
      refine Or.inr ⟨g, s, inf F', (f s).closed F' fun n => ?_, hg, hk⟩
      have h₁ : .fin (g ++ take F' n) ≤ inf F := hk ▸ append_le_append_iff.2 (take_le F' n)
      have hg₁ : Trace.fin g ≤ .fin (g ++ take F' n) := fin_le_fin.2 (List.prefix_append _ _)
      obtain ⟨h, hh, hle⟩ := hF' _ h₁
      rcases hh with ⟨hh, hu⟩ | ⟨g', s', k', hk', hg', rfl⟩
      · exfalso
        have e := eq_of_finished_le hg hh (hg₁.trans hle)
        rw [hu g e] at hg
        exact WithBot.bot_ne_coe hg
      · obtain rfl := finished_unique hg hg' (hg₁.trans hle) (fin_le_append g' k')
        obtain rfl : s = s' := WithBot.coe_injective (hg.symm.trans hg')
        refine ⟨k', hk', (append_le_append_iff (g := g)).1 ?_⟩
        exact (show append g (.fin (take F' n)) ≤ _ from hle)
  · -- otherwise it is an infinite path of `H`
    push Not at hfin
    refine Or.inl ⟨H.closed F fun n => ?_, fun l e => nomatch e⟩
    obtain ⟨h, hh, hle⟩ := hF n
    rcases hh with ⟨hh, -⟩ | ⟨g, s, k, -, hg, rfl⟩
    · exact ⟨h, hh, hle⟩
    · rcases le_total_of_le hle (fin_le_append g k) with h' | h'
      · exact ⟨_, fin_mem_of_out_eq_coe hg, h'⟩
      · exact absurd (h'.trans (take_le F n)) (hfin g s hg)

theorem bindOut_bot (l : List ℕ) (hl : .fin l ∉ bindTraces H f) : bindOut H f l = ⊥ := by
  by_contra hne
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.1 hne
  obtain ⟨g, s, l', rfl, hg, hl'⟩ := bindOut_eq_coe_iff.1 ht.symm
  exact hl (Or.inr ⟨g, s, .fin l', fin_mem_of_out_eq_coe hl', hg, rfl⟩)

variable (H f) in
/-- Sequential composition (Back's `comp`): continue each finished path of `H`, with
outcome `s`, by the tree `f s`. -/
noncomputable def bind : ExecTree β where
  traces := bindTraces H f
  out := bindOut H f
  nonempty := bindTraces_nonempty
  flat := bindTraces_flat
  closed := bindTraces_closed
  out_bot := bindOut_bot

theorem mem_bind_traces {h : Trace} :
    h ∈ (H.bind f).traces ↔ (h ∈ H.traces ∧ ∀ l, h = .fin l → H.out l = ⊥) ∨
      ∃ g, ∃ s : α, ∃ k ∈ (f s).traces, H.out g = s ∧ h = append g k := Iff.rfl

theorem bind_out_append {g l : List ℕ} {s : α} (hg : H.out g = s) :
    (H.bind f).out (g ++ l) = (f s).out l :=
  bindOut_append hg

theorem bind_out_eq_coe_iff {l : List ℕ} {t : β} :
    (H.bind f).out l = t ↔
      ∃ g, ∃ s : α, ∃ l', l = g ++ l' ∧ H.out g = s ∧ (f s).out l' = t :=
  bindOut_eq_coe_iff

end bind

/-! ### Monad laws -/

theorem _root_.WithBot.eq_of_forall_coe_iff {x y : WithBot α} (h : ∀ t : α, x = t ↔ y = t) :
    x = y := by
  cases x with
  | bot =>
    cases y with
    | bot => rfl
    | coe t => exact absurd ((h t).2 rfl) WithBot.bot_ne_coe
  | coe s => exact ((h s).1 rfl).symm

theorem pure_bind (a : α) (f : α → ExecTree β) : (ExecTree.pure a).bind f = f a := by
  have hp : (ExecTree.pure a).out [] = a := pure_out_eq_coe_iff.2 ⟨rfl, rfl⟩
  ext1
  · ext h
    constructor
    · rintro (⟨hh, hu⟩ | ⟨g, s, k, hk, hg, rfl⟩)
      · exact absurd (hu [] hh) (hp ▸ WithBot.coe_ne_bot)
      · obtain ⟨rfl, rfl⟩ := pure_out_eq_coe_iff.1 hg
        rwa [append_nil]
    · exact fun hh => Or.inr ⟨[], a, h, hh, hp, (append_nil h).symm⟩
  · funext l
    exact bind_out_append (l := l) hp

theorem bind_pure (H : ExecTree α) : H.bind ExecTree.pure = H := by
  ext1
  · ext h
    constructor
    · rintro (⟨hh, -⟩ | ⟨g, s, k, hk, hg, rfl⟩)
      · exact hh
      · obtain rfl : k = .fin [] := hk
        simpa only [append_fin, List.append_nil] using fin_mem_of_out_eq_coe hg
    · intro hh
      by_cases hfin : ∃ g, ∃ s : α, h = .fin g ∧ H.out g = s
      · obtain ⟨g, s, rfl, hg⟩ := hfin
        exact Or.inr ⟨g, s, .fin [], rfl, hg, by simp only [append_fin, List.append_nil]⟩
      · exact Or.inl ⟨hh, fun l e => out_eq_bot_iff.2 fun s hs => hfin ⟨l, s, e, hs⟩⟩
  · funext l
    refine WithBot.eq_of_forall_coe_iff fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨g, s, l', rfl, hg, hl'⟩ := bind_out_eq_coe_iff.1 ht
      obtain ⟨rfl, rfl⟩ := pure_out_eq_coe_iff.1 hl'
      rwa [List.append_nil]
    · exact bind_out_eq_coe_iff.2 ⟨l, t, [], (List.append_nil l).symm, ht,
        pure_out_eq_coe_iff.2 ⟨rfl, rfl⟩⟩

theorem bind_assoc (H : ExecTree α) (f : α → ExecTree β) (g : β → ExecTree γ) :
    (H.bind f).bind g = H.bind fun a => (f a).bind g := by
  ext1
  · ext h
    constructor
    · rintro (⟨⟨hh, hu⟩ | ⟨g₁, s, k₁, hk₁, hg₁, rfl⟩, hu'⟩ |
        ⟨g', t', k, hk, hg', rfl⟩)
      · exact Or.inl ⟨hh, hu⟩
      · -- an unfinished path of `f s`, grafted onto `g₁`
        refine Or.inr ⟨g₁, s, k₁, Or.inl ⟨hk₁, fun l₁ e => ?_⟩, hg₁, rfl⟩
        subst e
        have := hu' (g₁ ++ l₁) rfl
        rwa [bind_out_append hg₁] at this
      · obtain ⟨g₁, s, l₁, rfl, hg₁, hl₁⟩ := bind_out_eq_coe_iff.1 hg'
        exact Or.inr ⟨g₁, s, append l₁ k, Or.inr ⟨l₁, t', k, hk, hl₁, rfl⟩, hg₁,
          (append_append _ _ _).symm⟩
    · rintro (⟨hh, hu⟩ |
        ⟨g₁, s, k', ⟨hk', hu'⟩ | ⟨l₁, t', k, hk, hl₁, rfl⟩, hg₁, rfl⟩)
      · refine Or.inl ⟨Or.inl ⟨hh, hu⟩, fun l e => out_eq_bot_iff.2 fun t ht => ?_⟩
        subst e
        obtain ⟨g₁, s, l₁, rfl, hg₁, -⟩ := bind_out_eq_coe_iff.1 ht
        have e := eq_of_finished_le hg₁ hh (fin_le_fin.2 (List.prefix_append _ _))
        rw [hu g₁ e] at hg₁
        exact WithBot.bot_ne_coe hg₁
      · refine Or.inl ⟨Or.inr ⟨g₁, s, k', hk', hg₁, rfl⟩, fun l e => ?_⟩
        obtain ⟨l', rfl, rfl⟩ := append_eq_fin_iff.1 e
        rw [bind_out_append hg₁]
        exact hu' l' rfl
      · exact Or.inr ⟨g₁ ++ l₁, t', k, hk, by rw [bind_out_append hg₁, hl₁],
          append_append _ _ _⟩
  · funext l
    refine WithBot.eq_of_forall_coe_iff fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨g', t', l'', rfl, hg', hl''⟩ := bind_out_eq_coe_iff.1 ht
      obtain ⟨g₁, s, l₁, rfl, hg₁, hl₁⟩ := bind_out_eq_coe_iff.1 hg'
      exact bind_out_eq_coe_iff.2 ⟨g₁, s, l₁ ++ l'', List.append_assoc _ _ _, hg₁,
        bind_out_eq_coe_iff.2 ⟨l₁, t', l'', rfl, hl₁, hl''⟩⟩
    · obtain ⟨g₁, s, m, rfl, hg₁, hm⟩ := bind_out_eq_coe_iff.1 ht
      obtain ⟨l₁, t', l'', rfl, hl₁, hl''⟩ := bind_out_eq_coe_iff.1 hm
      exact bind_out_eq_coe_iff.2 ⟨g₁ ++ l₁, t', l'', (List.append_assoc _ _ _).symm,
        bind_out_eq_coe_iff.2 ⟨g₁, s, l₁, rfl, hg₁, hl₁⟩, hl''⟩

noncomputable instance : Monad ExecTree where
  pure := ExecTree.pure
  bind := ExecTree.bind

instance : LawfulMonad ExecTree :=
  LawfulMonad.mk' ExecTree
    (id_map := bind_pure)
    (pure_bind := pure_bind)
    (bind_assoc := bind_assoc)

end ExecTree
