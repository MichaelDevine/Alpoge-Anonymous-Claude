module

public import Proofs.Matrix.MatrixFinset3
public import Proofs.General.IInf
public import Proofs.Finset.FinsetMod4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5798

variable {ρ κ ρ' κ' : Type} {I : Finset auxDef_9505} {E : Finset ℝ} {q J : auxDef_6965 auxDef_9505} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : aux_sym_10109 auxDef_9505 ρ κ}
  {s' : aux_sym_10109 auxDef_9505 ρ' κ'}

theorem aux_lem_26612 (hq : matrixDef_257 I E q) (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : aux_sym_10109 auxDef_9505 ρ₁ κ₁), t.AuxNs91 (aux_sym_141 I E) →
      q (s.aux_sym_39 t) ≤ q (s'.aux_sym_39 t) + c) : AuxNs297 (auxDef_7510 q) (aux_sym_205 hs) (aux_sym_205 hs') c := fun u =>
  u.aux_sym_294 fun ht => by
    rw [aux_eq_lem_623, aux_eq_lem_623, aux_eq_lem_5045 hq, aux_eq_lem_5045 hq]
    exact h _ ht

theorem aux_lem_28873 (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ (x : ρ → aux_sym_1917 auxDef_9505) (β : ρ → ℝ) (hx : ∀ j, aux_sym_141 I E (x j)),
    ∀ q : auxDef_6965 auxDef_9505, matrixDef_257 I E q → AuxNs297 (auxDef_7510 q) (aux_sym_205 (aux_lem_4578 hx β)) (aux_sym_205 hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => aux_lem_26612 hq _ _ fun t ht => ?_⟩
  have h : AuxNs5559 (aux_sym_10109.aux_decl_431 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact AuxNs5559.le hq (aux_lem_26103 (aux_lem_4578 (fun j => hs.1 _) _) ht) (aux_lem_26103 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.aux_sym_39 (AuxNs5559.aux_sym_169 t))

theorem aux_lem_178 (hq : matrixDef_257 I E q) (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (aux_sym_6589 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : AuxNs297 (auxDef_7510 q) (aux_sym_205 hs') (aux_sym_205 hs) 0 := by
  classical
  refine aux_lem_26612 hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.aux_sym_39 t) (s'.aux_sym_39 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (aux_lem_26103 hs ht) (aux_lem_26103 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, Matrix.fromBlocks_multiply, aux_sym_6589]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra aux_sym_8036
        exact hi (Matrix.one_apply_ne aux_sym_8036)
      exact ⟨rfl, le_rfl⟩

theorem of_matrix_lem_233 (hq : matrixDef_257 I E q) (h_step_35581 : matrixDef_71 I E q) (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.aux_sym_55 u s').AuxNs91 (aux_sym_141 I E)) :
    AuxNs297 (auxDef_7510 q) (aux_sym_205 (aux_lem_26103 hs hs')) (aux_sym_205 hu) 0 := by
  refine aux_lem_26612 hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : AuxNs5559 ((s.aux_sym_55 u s').aux_sym_39 t) (s.aux_sym_55 (Matrix.fromCols u 0) (s'.aux_sym_39 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have aux_sym_6589 : (s.aux_sym_55 (Matrix.fromCols u 0) (s'.aux_sym_39 t)).AuxNs91 (aux_sym_141 I E) := by
    refine ⟨(aux_lem_26103 hs (aux_lem_26103 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (aux_lem_26103 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (aux_lem_24938 s s' t).eq hq (aux_lem_26103 (aux_lem_26103 hs hs') ht) (aux_lem_26103 hs (aux_lem_26103 hs' ht)),
    AuxNs199.eq hq (aux_lem_26103 hu ht) aux_sym_6589 ⟨_, _, hiso⟩]
  exact h_step_35581 _ _ _ hs (aux_lem_26103 hs' ht) aux_sym_6589

theorem aux_eq_lem_10185 [DecidableEq κ] (hprime : auxDef_13423 I E q ℓ) (hs : s.AuxNs91 (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) {i : κ} (hi : (s.aux_decl_835 i ℓ 1).AuxNs91 (aux_sym_141 I E)) :
    q ((s.aux_decl_835 i ℓ 1).aux_sym_39 s') = q (s.aux_sym_39 s') := by
  classical
  have e : (s.aux_decl_835 i ℓ 1).aux_sym_39 s' = (s.aux_sym_39 s').aux_decl_835 (.inl i) ℓ 1 := by
    simp only [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_10109.aux_decl_835]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (aux_lem_26103 hs hs') (e ▸ aux_lem_26103 hi hs')

end rel

variable {Δ : AuxNs2220 I E →+ ℝ} (hΔ : ∀ a b c, AuxNs297 (auxDef_7510 q) a b c → Δ a ≤ Δ b + c)

theorem aux_lem_4380 (Δ : AuxNs2220 I E →+ ℝ) : auxDef_8683 I E (auxDef_2995 Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [aux_eq_lem_1566 _ (aux_lem_26103 hs hs'), aux_eq_lem_1566 _ hs, aux_eq_lem_1566 _ hs', ← aux_eq_lem_623, map_add]

include hΔ

theorem aux_eq_lem_1891 (hq : matrixDef_257 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : aux_sym_10109 auxDef_9505 ρ κ}
    (h₁ : s₁.AuxNs91 (aux_sym_141 I E)) (h₂ : s₂.AuxNs91 (aux_sym_141 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : aux_sym_10109 auxDef_9505 ρ₁ κ₁), t.AuxNs91 (aux_sym_141 I E) →
      q (s₁.aux_sym_39 t) = q (s₂.aux_sym_39 t) + c) : auxDef_2995 Δ s₁ = auxDef_2995 Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (aux_lem_26612 hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (aux_lem_26612 hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [aux_eq_lem_1566 _ h₁, aux_eq_lem_1566 _ h₂]
  linarith

theorem aux_eq_lem_12565 (hq : matrixDef_257 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (h₁ : s₁.AuxNs91 (aux_sym_141 I E)) (h₂ : s₂.AuxNs91 (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : aux_sym_10109 auxDef_9505 ρ₁ κ₁), t.AuxNs91 (aux_sym_141 I E) →
      q (s₁.aux_sym_39 t) = q (s₂.aux_sym_39 t) + c) : auxDef_2995 Δ (s₁.aux_sym_39 s') = auxDef_2995 Δ (s₂.aux_sym_39 s') + c := by
  have e₁ : auxDef_2995 Δ (s₁.aux_sym_39 s') = auxDef_2995 Δ s₁ + auxDef_2995 Δ s' := aux_lem_4380 Δ _ _ h₁ hs'
  have e₂ : auxDef_2995 Δ (s₂.aux_sym_39 s') = auxDef_2995 Δ s₂ + auxDef_2995 Δ s' := aux_lem_4380 Δ _ _ h₂ hs'
  rw [e₁, e₂, aux_eq_lem_1891 hΔ hq h₁ h₂ h, add_right_comm]

theorem aux_le_lem_3205 (hq : matrixDef_257 I E q) (hsub : auxDef_11615 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) : auxDef_2995 Δ s ≤ q s := by
  have h : AuxNs297 (auxDef_7510 q) (aux_sym_205 hs) 0 (q s) := fun u => u.aux_sym_294 fun ht => by
    rw [zero_add, aux_eq_lem_623, aux_eq_lem_5045 hq, aux_eq_lem_5045 hq, add_comm]
    exact hsub _ _ hs ht
  rw [aux_eq_lem_1566 _ hs]
  simpa using hΔ _ _ _ h

theorem aux_lem_21536 (hq : AuxStruct60 I E q J ℓ) (hsub : auxDef_11615 I E q) : AuxStruct60 I E (auxDef_2995 Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ aux_sym_6589 hm := by
    beta_reduce
    rw [aux_eq_lem_1566 _ hs, aux_eq_lem_1566 _ hs']
    simpa using hΔ _ _ _ (aux_lem_178 hq.mono hs hs' h₁ h₂ aux_sym_6589 hm)
  aux_sym_9805 s u s' hs hs' hu := by
    beta_reduce
    rw [aux_eq_lem_1566 _ (aux_lem_26103 hs hs'), aux_eq_lem_1566 _ hu]
    simpa using hΔ _ _ _ (of_matrix_lem_233 hq.mono hq.aux_sym_9805 hs hs' hu)
  prime s i hs hi := by
    simpa using aux_eq_lem_1891 hΔ hq.mono hi hs (c := 0) fun t ht => by rw [aux_eq_lem_10185 hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have aux_sym_6589 : (s.auxDef_11642 (aux_sym_1917.move g)).AuxNs91 (aux_sym_141 I E) := ⟨fun i => aux_lem_15804 (hs.1 i) hg, hs.2⟩
    simpa using aux_eq_lem_12565 hΔ hq.mono aux_sym_6589 hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have aux_sym_6589 : (s.auxDef_11642 fun x => x.add x').AuxNs91 (aux_sym_141 I E) := ⟨fun i => aux_lem_18312 (hs.1 i) hx, hs.2⟩
    simpa using aux_eq_lem_12565 hΔ hq.mono aux_sym_6589 hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    aux_eq_lem_12565 hΔ hq.mono (s₁ := s.aux_sym_2890 fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (aux_le_lem_3205 hΔ hq.mono hsub hs).trans (hq.le s hs)

end aux_sym_4249.AuxNs65.AuxNs5798
