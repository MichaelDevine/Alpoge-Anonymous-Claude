import Proofs.WittSubspace.AllDegreesFormLinIndepEq

open scoped Kronecker
noncomputable section
namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open PlacedTensorLiouville Matrix

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def matrixDef_320 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def CoreArithmeticNs50 (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem matrix_sum_le_lem {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_eq_zero_lem_80]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem core_arithmetic_le_lem_4274 {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem matrix_eq_lem_150 [DecidableEq n] (X : M.Sub (ι × n)) : CoreArithmeticNs50 X 1 := by
  rw [CoreArithmeticNs50, one_kronecker_one, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem CoreArithmeticNs50.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : CoreArithmeticNs50 X T) (h' : CoreArithmeticNs50 X T') :
    CoreArithmeticNs50 X (T + T') := by
  rw [CoreArithmeticNs50, kronecker_add]
  exact (matrix_sum_le_lem _ _ X).trans (sup_le h h')

theorem CoreArithmeticNs50.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : CoreArithmeticNs50 X T) (s : K) : CoreArithmeticNs50 X (s • T) := by
  rw [CoreArithmeticNs50, kronecker_smul]
  exact (core_arithmetic_le_lem_4274 s _ X).trans h

theorem matrix_eq_lem_1774 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem CoreArithmeticNs50.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : CoreArithmeticNs50 X T) (h' : CoreArithmeticNs50 X T') :
    CoreArithmeticNs50 X (T * T') := by
  rw [CoreArithmeticNs50, matrix_eq_lem_1774, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h').trans h

section FinrankLinIndepSubmoduleStruct2
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem matrix_eq_lem_1522 [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem matrix_linear_eq_of_matrix_lem_1406 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem matrix_linear_eq_of_matrix_lem_1068 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem matrix_linear_eq_of_matrix_lem_1424 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end FinrankLinIndepSubmoduleStruct2

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem card_norm_ne_lem [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, CoreArithmeticNs50 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, CoreArithmeticNs50 X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, CoreArithmeticNs50 X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, matrix_eq_lem_150 X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_step_hyp_26468⟩ := ih
      have h1 := matrix_linear_eq_of_matrix_lem_1068 V (hχ (c i j)) (matrix_linear_eq_of_matrix_lem_1424 V (-χ j (c i j)) (matrix_eq_lem_1522 V))
      have h2 := matrix_linear_eq_of_matrix_lem_1406 V (matrix_linear_eq_of_matrix_lem_1424 V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_step_hyp_26468
      refine ⟨_, (((hX _).add ((matrix_eq_lem_150 X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_step_hyp_26468⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_step_hyp_26468.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have coeff_ne_zero_of_val_lem := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ coeff_ne_zero_of_val_lem
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem matrix_eq_lem_702 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arithmeticAction M.W (matrixDef_320 ι (V i)) x k := by
  simp only [matrix_sum_iff_lem_12, kroneckerMap_apply, matrixDef_320, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem matrix_ne_lem_18 (s : K) (v : n → K) : matrixDef_320 ι (fun l => s * v l) = s • matrixDef_320 ι v := by
  ext k p
  simp only [matrixDef_320, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrix_eq_lem_1162 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, CoreArithmeticNs50 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun i => X.map (matrixDef_320 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (matrix_eq_lem_702 V x k i).symm
  · intro z hz
    have hz' := fun i => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hz i
    choose y hy hyz using hz'
    choose D hD h_step_hyp_26468 using card_norm_ne_lem ρ V χ c X hX hχ hc
    refine ⟨∑ i, arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arithmeticAction M.W (matrixDef_320 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← core_arithmetic_eq_lem_24950, ← matrix_eq_lem_1774, h_step_hyp_26468 i, matrix_eq_lem_702, row, matrix_ne_lem_18, convex_measure_eq_lem_5700, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem matrix_sum_eq_lem_62 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, CoreArithmeticNs50 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixDef_320 ι (V i))) := by
  rw [matrix_eq_lem_1162 ρ V χ c X hX hχ hc, ConvexMeasureNs826.card_sum_eq_lem_26]

theorem matrix_le_lem_134 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (h_log_hyp_334 : CoreArithmeticNs50 X A) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ ConvexMeasureNs826.matrixLinearDef_900 X := by
  have h := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_log_hyp_334 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_)
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_1774, hA, kronecker_zero, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
  linarith [ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone hle]

theorem matrix_le_lem_38 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrix_eq_lem_1774, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact ConvexMeasureNs826.matrix_le_lem_96 _ _

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144
