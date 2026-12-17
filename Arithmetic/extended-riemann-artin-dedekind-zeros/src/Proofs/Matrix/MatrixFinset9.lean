module

public import Proofs.Matrix.MatrixFinset10
public import Proofs.General.IInf2
public import Proofs.Finset.FinsetMod31

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5798

variable {ρ κ ρ' κ' : Type} {I : Finset auxDef_9505} {E : Finset ℝ} {q J : auxDef_6965 auxDef_9505} {ℓ : ℕ}

private theorem AuxNs199.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 auxDef_9505 → Prop}
    {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hI : AuxNs199 s s') (hs : s.AuxNs91 Q) : s'.AuxNs91 Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}

theorem aux_lem_26612 (hq : matrixDef_257 I E q) (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : aux_sym_10109 auxDef_9505 ρ₁ κ₁), t.AuxNs91 (aux_sym_141 I E) → q (s.aux_sym_39 t) ≤ q (s'.aux_sym_39 t) + c) :
    AuxNs297 (auxDef_7510 q) (aux_sym_205 hs) (aux_sym_205 hs') c := fun u => AuxNs2220.aux_sym_294 u fun ht => by
  rw [aux_eq_lem_623, aux_eq_lem_623, aux_eq_lem_5045 hq, aux_eq_lem_5045 hq]
  exact h _ ht

theorem aux_lem_28873 (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ (x : ρ → aux_sym_1917 auxDef_9505) (β : ρ → ℝ)
    (hx : ∀ j, aux_sym_141 I E (x j)),
    ∀ q : auxDef_6965 auxDef_9505, matrixDef_257 I E q → AuxNs297 (auxDef_7510 q) (aux_sym_205 (aux_lem_4578 hx β)) (aux_sym_205 hs) 0 := by
  choose g hg using hs.2
  have hA : AuxNs5559 (aux_sym_10109.aux_decl_431 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => aux_lem_26612 hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact AuxNs5559.le (e := .sumCongr (.refl _) (.refl _)) hq
    (aux_lem_26103 (aux_lem_4578 (fun j => hs.1 (g j)) _) ht) (aux_lem_26103 hs ht) (hA.aux_sym_39 (.aux_sym_169 t))

theorem aux_lem_178 (hq : matrixDef_257 I E q) (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (aux_sym_6589 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    AuxNs297 (auxDef_7510 q) (aux_sym_205 hs') (aux_sym_205 hs) 0 := by
  refine aux_lem_26612 hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (aux_lem_26103 hs ht) (aux_lem_26103 hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_6589]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra aux_sym_8036; exact h (Matrix.one_apply_ne aux_sym_8036)
      exact ⟨rfl, le_rfl⟩

theorem of_matrix_lem_233 (hq : matrixDef_257 I E q) (h_step_35581 : matrixDef_71 I E q) (hs : s.AuxNs91 (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) {u : Matrix ρ κ' ℤ} (hu : (s.aux_sym_55 u s').AuxNs91 (aux_sym_141 I E)) :
    AuxNs297 (auxDef_7510 q) (aux_sym_205 (aux_lem_26103 hs hs')) (aux_sym_205 hu) 0 := by
  refine aux_lem_26612 hq _ hu fun t ht => ?_
  have hA : AuxNs199 ((s.aux_sym_55 u s').aux_sym_39 t) (s.aux_sym_55 (Matrix.fromCols u 0) (s'.aux_sym_39 t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (aux_lem_26103 hu ht)
  rw [add_zero, AuxNs199.eq hq (aux_lem_26103 (aux_lem_26103 hs hs') ht) (aux_lem_26103 hs (aux_lem_26103 hs' ht))
    (aux_lem_24938 s s' t), AuxNs199.eq hq (aux_lem_26103 hu ht) hB hA]
  exact h_step_35581 _ _ _ hs (aux_lem_26103 hs' ht) hB

theorem aux_eq_lem_10185 [DecidableEq κ] (hprime : auxDef_13423 I E q ℓ) (hs : s.AuxNs91 (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) {i : κ} (hi : (s.aux_decl_835 i ℓ 1).AuxNs91 (aux_sym_141 I E)) :
    q ((s.aux_decl_835 i ℓ 1).aux_sym_39 s') = q (s.aux_sym_39 s') := by
  classical
  have e : (s.aux_decl_835 i ℓ 1).aux_sym_39 s' = (s.aux_sym_39 s').aux_decl_835 (.inl i) ℓ 1 := by
    simp only [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_10109.aux_decl_835]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (aux_lem_26103 hs hs') (e ▸ aux_lem_26103 hi hs')

end rel

variable {Δ : AuxNs2220 I E →+ ℝ} (hΔ : ∀ a b c, AuxNs297 (auxDef_7510 q) a b c → Δ a ≤ Δ b + c)

theorem aux_lem_4380 (Δ : AuxNs2220 I E →+ ℝ) : auxDef_8683 I E (auxDef_2995 Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [aux_eq_lem_1566 _ hs, aux_eq_lem_1566 _ hs', aux_eq_lem_1566 _ (aux_lem_26103 hs hs'),
    ← map_add, aux_eq_lem_623]

include hΔ

theorem aux_eq_lem_1891 (hq : matrixDef_257 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : aux_sym_10109 auxDef_9505 ρ κ} (h₁ : s₁.AuxNs91 (aux_sym_141 I E)) (h₂ : s₂.AuxNs91 (aux_sym_141 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : aux_sym_10109 auxDef_9505 ρ₁ κ₁),
      t.AuxNs91 (aux_sym_141 I E) → q (s₁.aux_sym_39 t) = q (s₂.aux_sym_39 t) + c) :
    auxDef_2995 Δ s₁ = auxDef_2995 Δ s₂ + c := by
  rw [aux_eq_lem_1566 _ h₁, aux_eq_lem_1566 _ h₂]
  refine le_antisymm (hΔ _ _ _ (aux_lem_26612 hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (aux_lem_26612 hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem aux_eq_lem_12565 (hq : matrixDef_257 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
    (h₁ : s₁.AuxNs91 (aux_sym_141 I E)) (h₂ : s₂.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : aux_sym_10109 auxDef_9505 ρ₁ κ₁), t.AuxNs91 (aux_sym_141 I E) → q (s₁.aux_sym_39 t) = q (s₂.aux_sym_39 t) + c) :
    auxDef_2995 Δ (s₁.aux_sym_39 s') = auxDef_2995 Δ (s₂.aux_sym_39 s') + c := by
  linarith [aux_lem_4380 Δ _ _ h₁ hs', aux_lem_4380 Δ _ _ h₂ hs', aux_eq_lem_1891 hΔ hq h₁ h₂ h]

theorem aux_le_lem_3205 (hq : matrixDef_257 I E q) (hsub : auxDef_11615 I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) : auxDef_2995 Δ s ≤ q s := by
  have h := hΔ (aux_sym_205 hs) 0 (q s) fun u => AuxNs2220.aux_sym_294 u fun ht => by
    rw [aux_eq_lem_623, AuxNs2220.aux_eq_lem_108, aux_eq_lem_5045 hq, aux_eq_lem_5045 hq, add_comm]
    exact hsub _ _ hs ht
  rw [aux_eq_lem_1566 _ hs]
  simpa using h

theorem aux_lem_21536 (hq : AuxStruct60 I E q J ℓ) (hsub : auxDef_11615 I E q) : AuxStruct60 I E (auxDef_2995 Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ aux_sym_6589 hm
    simpa [aux_eq_lem_1566 _ hs, aux_eq_lem_1566 _ hs'] using hΔ _ _ _ (aux_lem_178 hq.mono hs hs' h₁ h₂ aux_sym_6589 hm)
  aux_sym_9805 := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [aux_eq_lem_1566 _ hu, aux_eq_lem_1566 _ (aux_lem_26103 hs hs')] using
      hΔ _ _ _ (of_matrix_lem_233 hq.mono hq.aux_sym_9805 hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (aux_eq_lem_1891 hΔ hq.mono hi hs fun t ht =>
      (aux_eq_lem_10185 hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (aux_eq_lem_12565 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => aux_lem_15804 (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (aux_eq_lem_12565 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => aux_lem_18312 (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine aux_eq_lem_12565 hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (aux_le_lem_3205 hΔ hq.mono hsub hs).trans (hq.le s hs)

end aux_sym_4249.AuxNs65.AuxNs5798
