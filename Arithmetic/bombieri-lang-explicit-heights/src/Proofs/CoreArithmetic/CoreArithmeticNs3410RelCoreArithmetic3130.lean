module

public import Proofs.CoreArithmetic.CoreArithmeticNs3410ConvexMeasure1378
public import Proofs.CoreArithmetic.CoreArithmeticNs3410MatrixLinearNs100
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraph1578

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

variable {ρ κ ρ' κ' : Type} {I : Finset matrixDef_658} {E : Finset ℝ} {q J : MatrixStruct66 matrixDef_658} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
  {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}

theorem core_arithmetic_prop_lem_3130 (hq : IsMatrixNeZeroPred10 I E q) (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁), t.CoreArithmeticModelNs (Local2 I E) →
      q (s.core_arithmetic_prop_lem_8 t) ≤ q (s'.core_arithmetic_prop_lem_8 t) + c) : MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred hs) (IsSubmoduleIffPred hs') c := fun u =>
  u.propIndicator fun ht => by
    rw [core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 hq, core_arithmetic_eq_lem_7802 hq]
    exact h _ ht

theorem core_arithmetic_prop_lem_3372 (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ (x : ρ → ConvexMeasureNs406 matrixDef_658) (β : ρ → ℝ) (hx : ∀ j, Local2 I E (x j)),
    ∀ q : MatrixStruct66 matrixDef_658, IsMatrixNeZeroPred10 I E q → MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred (core_arithmetic_eq_lem_3492 hx β)) (IsSubmoduleIffPred hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => core_arithmetic_prop_lem_3130 hq _ _ fun t ht => ?_⟩
  have h : CoreArithmeticNs3258 (WittSubspaceNs1120.prod_eq_lem_8 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact CoreArithmeticNs3258.le hq (convex_measure_prop_lem_1378 (core_arithmetic_eq_lem_3492 (fun j => hs.1 _) _) ht) (convex_measure_prop_lem_1378 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.core_arithmetic_prop_lem_8 (CoreArithmeticNs3258.core_arithmetic_eq_lem_114 t))

theorem core_arithmetic_le_lem_42 (hq : IsMatrixNeZeroPred10 I E q) (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (core_arithmetic_eq_lem_15176 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred hs') (IsSubmoduleIffPred hs) 0 := by
  classical
  refine core_arithmetic_prop_lem_3130 hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.core_arithmetic_prop_lem_8 t) (s'.core_arithmetic_prop_lem_8 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (convex_measure_prop_lem_1378 hs ht) (convex_measure_prop_lem_1378 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, Matrix.fromBlocks_multiply, core_arithmetic_eq_lem_15176]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra coeff_ne_zero_of_val_lem
        exact hi (Matrix.one_apply_ne coeff_ne_zero_of_val_lem)
      exact ⟨rfl, le_rfl⟩

theorem core_arithmetic_prop_of_matrix_lem_78 (hq : IsMatrixNeZeroPred10 I E q) (h_eq_hyp_6180 : IsMatrixLePred8 I E q) (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.core_arithmetic_prop_of_matrix_lem u s').CoreArithmeticModelNs (Local2 I E)) :
    MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred (convex_measure_prop_lem_1378 hs hs')) (IsSubmoduleIffPred hu) 0 := by
  refine core_arithmetic_prop_lem_3130 hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : CoreArithmeticNs3258 ((s.core_arithmetic_prop_of_matrix_lem u s').core_arithmetic_prop_lem_8 t) (s.core_arithmetic_prop_of_matrix_lem (Matrix.fromCols u 0) (s'.core_arithmetic_prop_lem_8 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have core_arithmetic_eq_lem_15176 : (s.core_arithmetic_prop_of_matrix_lem (Matrix.fromCols u 0) (s'.core_arithmetic_prop_lem_8 t)).CoreArithmeticModelNs (Local2 I E) := by
    refine ⟨(convex_measure_prop_lem_1378 hs (convex_measure_prop_lem_1378 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (convex_measure_prop_lem_1378 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (core_arithmetic_prop_lem_2912 s s' t).eq hq (convex_measure_prop_lem_1378 (convex_measure_prop_lem_1378 hs hs') ht) (convex_measure_prop_lem_1378 hs (convex_measure_prop_lem_1378 hs' ht)),
    MatrixLinearNs62.eq hq (convex_measure_prop_lem_1378 hu ht) core_arithmetic_eq_lem_15176 ⟨_, _, hiso⟩]
  exact h_eq_hyp_6180 _ _ _ hs (convex_measure_prop_lem_1378 hs' ht) core_arithmetic_eq_lem_15176

theorem core_arithmetic_eq_lem_15798 [DecidableEq κ] (hprime : TensorLiouvilleStruct52 I E q ℓ) (hs : s.CoreArithmeticModelNs (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {i : κ} (hi : (s.combinatorics_graph_eq_lem_4342 i ℓ 1).CoreArithmeticModelNs (Local2 I E)) :
    q ((s.combinatorics_graph_eq_lem_4342 i ℓ 1).core_arithmetic_prop_lem_8 s') = q (s.core_arithmetic_prop_lem_8 s') := by
  classical
  have e : (s.combinatorics_graph_eq_lem_4342 i ℓ 1).core_arithmetic_prop_lem_8 s' = (s.core_arithmetic_prop_lem_8 s').combinatorics_graph_eq_lem_4342 (.inl i) ℓ 1 := by
    simp only [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.combinatorics_graph_eq_lem_4342]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (convex_measure_prop_lem_1378 hs hs') (e ▸ convex_measure_prop_lem_1378 hi hs')

end rel

variable {Δ : ArtinGaloisNs950 I E →+ ℝ} (hΔ : ∀ a b c, MatrixLinearNs100 (coreArithmeticDef_1586 q) a b c → Δ a ≤ Δ b + c)

theorem core_arithmetic_eq_lem_3368 (Δ : ArtinGaloisNs950 I E →+ ℝ) : IsTensorLiouvilleEqPred54 I E (IsCoreArithmeticExistsPred118 Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [core_arithmetic_eq_lem_2244 _ (convex_measure_prop_lem_1378 hs hs'), core_arithmetic_eq_lem_2244 _ hs, core_arithmetic_eq_lem_2244 _ hs', ← core_arithmetic_eq_lem_828, map_add]

include hΔ

theorem core_arithmetic_eq_lem_2728 (hq : IsMatrixNeZeroPred10 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : WittSubspaceNs1120 matrixDef_658 ρ κ}
    (h₁ : s₁.CoreArithmeticModelNs (Local2 I E)) (h₂ : s₂.CoreArithmeticModelNs (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁), t.CoreArithmeticModelNs (Local2 I E) →
      q (s₁.core_arithmetic_prop_lem_8 t) = q (s₂.core_arithmetic_prop_lem_8 t) + c) : IsCoreArithmeticExistsPred118 Δ s₁ = IsCoreArithmeticExistsPred118 Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (core_arithmetic_prop_lem_3130 hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (core_arithmetic_prop_lem_3130 hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [core_arithmetic_eq_lem_2244 _ h₁, core_arithmetic_eq_lem_2244 _ h₂]
  linarith

theorem core_arithmetic_eq_lem_19456 (hq : IsMatrixNeZeroPred10 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (h₁ : s₁.CoreArithmeticModelNs (Local2 I E)) (h₂ : s₂.CoreArithmeticModelNs (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁), t.CoreArithmeticModelNs (Local2 I E) →
      q (s₁.core_arithmetic_prop_lem_8 t) = q (s₂.core_arithmetic_prop_lem_8 t) + c) : IsCoreArithmeticExistsPred118 Δ (s₁.core_arithmetic_prop_lem_8 s') = IsCoreArithmeticExistsPred118 Δ (s₂.core_arithmetic_prop_lem_8 s') + c := by
  have e₁ : IsCoreArithmeticExistsPred118 Δ (s₁.core_arithmetic_prop_lem_8 s') = IsCoreArithmeticExistsPred118 Δ s₁ + IsCoreArithmeticExistsPred118 Δ s' := core_arithmetic_eq_lem_3368 Δ _ _ h₁ hs'
  have e₂ : IsCoreArithmeticExistsPred118 Δ (s₂.core_arithmetic_prop_lem_8 s') = IsCoreArithmeticExistsPred118 Δ s₂ + IsCoreArithmeticExistsPred118 Δ s' := core_arithmetic_eq_lem_3368 Δ _ _ h₂ hs'
  rw [e₁, e₂, core_arithmetic_eq_lem_2728 hΔ hq h₁ h₂ h, add_right_comm]

theorem core_arithmetic_le_lem_2120 (hq : IsMatrixNeZeroPred10 I E q) (hsub : IsTensorLiouvilleLePred6 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) : IsCoreArithmeticExistsPred118 Δ s ≤ q s := by
  have h : MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred hs) 0 (q s) := fun u => u.propIndicator fun ht => by
    rw [zero_add, core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 hq, core_arithmetic_eq_lem_7802 hq, add_comm]
    exact hsub _ _ hs ht
  rw [core_arithmetic_eq_lem_2244 _ hs]
  simpa using hΔ _ _ _ h

theorem core_arithmetic_prop_lem_2536 (hq : TensorLiouvilleStruct6 I E q J ℓ) (hsub : IsTensorLiouvilleLePred6 I E q) : TensorLiouvilleStruct6 I E (IsCoreArithmeticExistsPred118 Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ core_arithmetic_eq_lem_15176 hm := by
    beta_reduce
    rw [core_arithmetic_eq_lem_2244 _ hs, core_arithmetic_eq_lem_2244 _ hs']
    simpa using hΔ _ _ _ (core_arithmetic_le_lem_42 hq.mono hs hs' h₁ h₂ core_arithmetic_eq_lem_15176 hm)
  det_eq_lem_342 s u s' hs hs' hu := by
    beta_reduce
    rw [core_arithmetic_eq_lem_2244 _ (convex_measure_prop_lem_1378 hs hs'), core_arithmetic_eq_lem_2244 _ hu]
    simpa using hΔ _ _ _ (core_arithmetic_prop_of_matrix_lem_78 hq.mono hq.det_eq_lem_342 hs hs' hu)
  prime s i hs hi := by
    simpa using core_arithmetic_eq_lem_2728 hΔ hq.mono hi hs (c := 0) fun t ht => by rw [core_arithmetic_eq_lem_15798 hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have core_arithmetic_eq_lem_15176 : (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).CoreArithmeticModelNs (Local2 I E) := ⟨fun i => combinatorics_graph_prop_lem_734 (hs.1 i) hg, hs.2⟩
    simpa using core_arithmetic_eq_lem_19456 hΔ hq.mono core_arithmetic_eq_lem_15176 hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have core_arithmetic_eq_lem_15176 : (s.convexMeasureDef_724 fun x => x.add x').CoreArithmeticModelNs (Local2 I E) := ⟨fun i => combinatorics_graph_le_lem_1734 (hs.1 i) hx, hs.2⟩
    simpa using core_arithmetic_eq_lem_19456 hΔ hq.mono core_arithmetic_eq_lem_15176 hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    core_arithmetic_eq_lem_19456 hΔ hq.mono (s₁ := s.convexMeasureDef_232 fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (core_arithmetic_le_lem_2120 hΔ hq.mono hsub hs).trans (hq.le s hs)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
