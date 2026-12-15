module

public import Proofs.CoreArithmetic.CoreArithmeticNs3410ConvexMeasure1378Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3410MatrixLinearNs100Part2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraph734

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

variable {ρ κ ρ' κ' : Type} {I : Finset matrixDef_658} {E : Finset ℝ} {q J : MatrixStruct66 matrixDef_658} {ℓ : ℕ}

private theorem MatrixLinearNs62.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 matrixDef_658 → Prop}
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hI : MatrixLinearNs62 s s') (hs : s.CoreArithmeticModelNs Q) : s'.CoreArithmeticModelNs Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}

theorem core_arithmetic_prop_lem_3130 (hq : IsMatrixNeZeroPred10 I E q) (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁), t.CoreArithmeticModelNs (Local2 I E) → q (s.core_arithmetic_prop_lem_8 t) ≤ q (s'.core_arithmetic_prop_lem_8 t) + c) :
    MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred hs) (IsSubmoduleIffPred hs') c := fun u => ArtinGaloisNs950.propIndicator u fun ht => by
  rw [core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 hq, core_arithmetic_eq_lem_7802 hq]
  exact h _ ht

theorem core_arithmetic_prop_lem_3372 (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ (x : ρ → ConvexMeasureNs406 matrixDef_658) (β : ρ → ℝ)
    (hx : ∀ j, Local2 I E (x j)),
    ∀ q : MatrixStruct66 matrixDef_658, IsMatrixNeZeroPred10 I E q → MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred (core_arithmetic_eq_lem_3492 hx β)) (IsSubmoduleIffPred hs) 0 := by
  choose g hg using hs.2
  have hA : CoreArithmeticNs3258 (WittSubspaceNs1120.prod_eq_lem_8 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => core_arithmetic_prop_lem_3130 hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact CoreArithmeticNs3258.le (e := .sumCongr (.refl _) (.refl _)) hq
    (convex_measure_prop_lem_1378 (core_arithmetic_eq_lem_3492 (fun j => hs.1 (g j)) _) ht) (convex_measure_prop_lem_1378 hs ht) (hA.core_arithmetic_prop_lem_8 (.core_arithmetic_eq_lem_114 t))

theorem core_arithmetic_le_lem_42 (hq : IsMatrixNeZeroPred10 I E q) (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (core_arithmetic_eq_lem_15176 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred hs') (IsSubmoduleIffPred hs) 0 := by
  refine core_arithmetic_prop_lem_3130 hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (convex_measure_prop_lem_1378 hs ht) (convex_measure_prop_lem_1378 hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, core_arithmetic_eq_lem_15176]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra coeff_ne_zero_of_val_lem; exact h (Matrix.one_apply_ne coeff_ne_zero_of_val_lem)
      exact ⟨rfl, le_rfl⟩

theorem core_arithmetic_prop_of_matrix_lem_78 (hq : IsMatrixNeZeroPred10 I E q) (h_eq_hyp_6180 : IsMatrixLePred8 I E q) (hs : s.CoreArithmeticModelNs (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {u : Matrix ρ κ' ℤ} (hu : (s.core_arithmetic_prop_of_matrix_lem u s').CoreArithmeticModelNs (Local2 I E)) :
    MatrixLinearNs100 (coreArithmeticDef_1586 q) (IsSubmoduleIffPred (convex_measure_prop_lem_1378 hs hs')) (IsSubmoduleIffPred hu) 0 := by
  refine core_arithmetic_prop_lem_3130 hq _ hu fun t ht => ?_
  have hA : MatrixLinearNs62 ((s.core_arithmetic_prop_of_matrix_lem u s').core_arithmetic_prop_lem_8 t) (s.core_arithmetic_prop_of_matrix_lem (Matrix.fromCols u 0) (s'.core_arithmetic_prop_lem_8 t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (convex_measure_prop_lem_1378 hu ht)
  rw [add_zero, MatrixLinearNs62.eq hq (convex_measure_prop_lem_1378 (convex_measure_prop_lem_1378 hs hs') ht) (convex_measure_prop_lem_1378 hs (convex_measure_prop_lem_1378 hs' ht))
    (core_arithmetic_prop_lem_2912 s s' t), MatrixLinearNs62.eq hq (convex_measure_prop_lem_1378 hu ht) hB hA]
  exact h_eq_hyp_6180 _ _ _ hs (convex_measure_prop_lem_1378 hs' ht) hB

theorem core_arithmetic_eq_lem_15798 [DecidableEq κ] (hprime : TensorLiouvilleStruct52 I E q ℓ) (hs : s.CoreArithmeticModelNs (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {i : κ} (hi : (s.combinatorics_graph_eq_lem_4342 i ℓ 1).CoreArithmeticModelNs (Local2 I E)) :
    q ((s.combinatorics_graph_eq_lem_4342 i ℓ 1).core_arithmetic_prop_lem_8 s') = q (s.core_arithmetic_prop_lem_8 s') := by
  classical
  have e : (s.combinatorics_graph_eq_lem_4342 i ℓ 1).core_arithmetic_prop_lem_8 s' = (s.core_arithmetic_prop_lem_8 s').combinatorics_graph_eq_lem_4342 (.inl i) ℓ 1 := by
    simp only [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.combinatorics_graph_eq_lem_4342]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (convex_measure_prop_lem_1378 hs hs') (e ▸ convex_measure_prop_lem_1378 hi hs')

end rel

variable {Δ : ArtinGaloisNs950 I E →+ ℝ} (hΔ : ∀ a b c, MatrixLinearNs100 (coreArithmeticDef_1586 q) a b c → Δ a ≤ Δ b + c)

theorem core_arithmetic_eq_lem_3368 (Δ : ArtinGaloisNs950 I E →+ ℝ) : IsTensorLiouvilleEqPred54 I E (IsCoreArithmeticExistsPred118 Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [core_arithmetic_eq_lem_2244 _ hs, core_arithmetic_eq_lem_2244 _ hs', core_arithmetic_eq_lem_2244 _ (convex_measure_prop_lem_1378 hs hs'),
    ← map_add, core_arithmetic_eq_lem_828]

include hΔ

theorem core_arithmetic_eq_lem_2728 (hq : IsMatrixNeZeroPred10 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : WittSubspaceNs1120 matrixDef_658 ρ κ} (h₁ : s₁.CoreArithmeticModelNs (Local2 I E)) (h₂ : s₂.CoreArithmeticModelNs (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁),
      t.CoreArithmeticModelNs (Local2 I E) → q (s₁.core_arithmetic_prop_lem_8 t) = q (s₂.core_arithmetic_prop_lem_8 t) + c) :
    IsCoreArithmeticExistsPred118 Δ s₁ = IsCoreArithmeticExistsPred118 Δ s₂ + c := by
  rw [core_arithmetic_eq_lem_2244 _ h₁, core_arithmetic_eq_lem_2244 _ h₂]
  refine le_antisymm (hΔ _ _ _ (core_arithmetic_prop_lem_3130 hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (core_arithmetic_prop_lem_3130 hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem core_arithmetic_eq_lem_19456 (hq : IsMatrixNeZeroPred10 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (h₁ : s₁.CoreArithmeticModelNs (Local2 I E)) (h₂ : s₂.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁), t.CoreArithmeticModelNs (Local2 I E) → q (s₁.core_arithmetic_prop_lem_8 t) = q (s₂.core_arithmetic_prop_lem_8 t) + c) :
    IsCoreArithmeticExistsPred118 Δ (s₁.core_arithmetic_prop_lem_8 s') = IsCoreArithmeticExistsPred118 Δ (s₂.core_arithmetic_prop_lem_8 s') + c := by
  linarith [core_arithmetic_eq_lem_3368 Δ _ _ h₁ hs', core_arithmetic_eq_lem_3368 Δ _ _ h₂ hs', core_arithmetic_eq_lem_2728 hΔ hq h₁ h₂ h]

theorem core_arithmetic_le_lem_2120 (hq : IsMatrixNeZeroPred10 I E q) (hsub : IsTensorLiouvilleLePred6 I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) : IsCoreArithmeticExistsPred118 Δ s ≤ q s := by
  have h := hΔ (IsSubmoduleIffPred hs) 0 (q s) fun u => ArtinGaloisNs950.propIndicator u fun ht => by
    rw [core_arithmetic_eq_lem_828, ArtinGaloisNs950.core_arithmetic_eq_lem_112, core_arithmetic_eq_lem_7802 hq, core_arithmetic_eq_lem_7802 hq, add_comm]
    exact hsub _ _ hs ht
  rw [core_arithmetic_eq_lem_2244 _ hs]
  simpa using h

theorem core_arithmetic_prop_lem_2536 (hq : TensorLiouvilleStruct6 I E q J ℓ) (hsub : IsTensorLiouvilleLePred6 I E q) : TensorLiouvilleStruct6 I E (IsCoreArithmeticExistsPred118 Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ core_arithmetic_eq_lem_15176 hm
    simpa [core_arithmetic_eq_lem_2244 _ hs, core_arithmetic_eq_lem_2244 _ hs'] using hΔ _ _ _ (core_arithmetic_le_lem_42 hq.mono hs hs' h₁ h₂ core_arithmetic_eq_lem_15176 hm)
  det_eq_lem_342 := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [core_arithmetic_eq_lem_2244 _ hu, core_arithmetic_eq_lem_2244 _ (convex_measure_prop_lem_1378 hs hs')] using
      hΔ _ _ _ (core_arithmetic_prop_of_matrix_lem_78 hq.mono hq.det_eq_lem_342 hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (core_arithmetic_eq_lem_2728 hΔ hq.mono hi hs fun t ht =>
      (core_arithmetic_eq_lem_15798 hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (core_arithmetic_eq_lem_19456 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => combinatorics_graph_prop_lem_734 (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (core_arithmetic_eq_lem_19456 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => combinatorics_graph_le_lem_1734 (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine core_arithmetic_eq_lem_19456 hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (core_arithmetic_le_lem_2120 hΔ hq.mono hsub hs).trans (hq.le s hs)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
