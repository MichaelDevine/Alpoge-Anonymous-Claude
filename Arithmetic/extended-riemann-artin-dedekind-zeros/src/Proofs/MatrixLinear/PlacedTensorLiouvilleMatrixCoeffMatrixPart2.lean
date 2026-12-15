module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section CoreArithmeticNs1118
variable {u : Matrix (Fin 2) (Fin 2) K}

private def IsMatrixCoeffMatrixEqZeroPred (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (matrixMatrixDef_274 u 0 ^ (j : ℕ) * matrixMatrixDef_274 u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_le_lem_144 (hu : u 0 1 = 0) (i j n : ℕ) : (matrixMatrixDef_274 u 0 ^ j * matrixMatrixDef_274 u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (matrixMatrixDef_274 u 1 ^ n).coeff (i - j) else 0 := by
  rw [show matrixMatrixDef_274 u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [matrixMatrixDef_274, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem matrix_linear_eq_lem_4592 (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * matrixDef_736 u e = IsMatrixCoeffMatrixEqZeroPred u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [matrixDef_736, IsMatrixCoeffMatrixEqZeroPred]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [matrixDef_736, coeff_le_lem_144 hu, ite_eq_right_iff]
    omega

private theorem matrix_det_coeff_ne_zero_lem_4 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (IsMatrixCoeffMatrixEqZeroPred u q e).det ≠ 0 := by
  obtain ⟨h_step_hyp_49946, h_step_hyp_13094⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [IsMatrixCoeffMatrixEqZeroPred, coeff_le_lem_144 hu, coeff_zero_eq_eval_zero]
    simp [matrixMatrixDef_274, h_step_hyp_49946, h_step_hyp_13094]
  · intro i j hij
    simp only [IsMatrixCoeffMatrixEqZeroPred, coeff_le_lem_144 hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem matrix_linear_eq_of_mono_lem_12 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (sum_eq_of_has_deriv_lem fun i : Fin q => X i).map (IsMatrixCoeffMatrixEqZeroPred u q e) ≤ sum_eq_of_has_deriv_lem fun i : Fin q => X i := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [matrix_linear_iff_lem_502] at hx ⊢
  intro i
  simp only [matrix_sum_iff_lem_12, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [IsMatrixCoeffMatrixEqZeroPred, coeff_le_lem_144 hu, hk]
    exact Submodule.zero_mem _

private theorem matrix_linear_le_of_matrix_det_lem_18 (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.matrixDef_556 (u * g) q X ≤ 𝔟.matrixDef_556 g q X := by
  classical
  have h_step_hyp_2964 : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := sum_eq_of_has_deriv_lem fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.mono_eq_lem_88 h_step_hyp_2964 q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ e, ConvexMeasureNs826.matrixLinearDef_900 (F e) ≤ 𝔟.matrixDef_556 g q X := fun e => by
    refine (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← ConvexMeasureNs826.core_arithmetic_prop_of_matrix_lem_88 (CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul _ (matrix_det_coeff_ne_zero_lem_4 hu hd q (e + q)).isUnit))]
    refine ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone ((CoreArithmeticNs170.Sub.matrix_le_lem _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (matrix_linear_eq_of_mono_lem_12 hu q _ hX))
    simp only [A, CoreArithmeticNs170.Sub.matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_104, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    rw [← matrix_linear_eq_lem_4592 hu (Nat.le_add_left q e), ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := ConvexMeasureNs826.tendsto_exists_of_mono_lem_10 F hF ⟨_, Set.forall_mem_range.2 supp_coeff_le_of_mvpoly_poly_lem_80⟩
  rw [MatrixLinearNs1896.matrixDef_556, inf_comm]
  erw [CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 hA.directed_le D]
  exact (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (iSup_le hb)).trans (le_of_tendsto' hlim supp_coeff_le_of_mvpoly_poly_lem_80)

private theorem matrix_linear_le_of_matrix_det_lem_14 (𝔟 : MatrixLinearNs1896 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_556 g' q X ≤ 𝔟.matrixDef_556 g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using matrix_linear_le_of_matrix_det_lem_18 𝔟 hg hu (by simp [hg, hg']) q hX

theorem MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_142 (𝔟 : MatrixLinearNs1896 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_556 g' q X = 𝔟.matrixDef_556 g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (matrix_linear_le_of_matrix_det_lem_14 𝔟 hg hg' h q hX) (matrix_linear_le_of_matrix_det_lem_14 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end CoreArithmeticNs1118

theorem matrix_linear_eq_lem_12868 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (sum_eq_of_has_deriv_lem A) = sum_eq_of_has_deriv_lem (M := N) fun j => φ.app Unit (A j) := by
  simp only [sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Hom.matrix_linear_le_lem_2032]
  congr 1; funext j; exact φ.matrix_fld_26 _ _

theorem MatrixLinearNs1896.matrix_linear_prop_lem_1738 (𝔟 : MatrixLinearNs1896 M) {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).matrixDef_556 g q (fun i => φ.app Unit (X i)) = 𝔟.matrixDef_556 g q X := by
  simp only [MatrixLinearNs1896.matrixDef_556, MatrixLinearNs1896.convex_measure_iff_of_matrix_lem_10 𝔟 φ hφ, ← matrix_linear_eq_lem_12868 φ fun i : Fin q => X i, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646]
  exact convex_measure_eq_lem_4046 φ hφ _ _

private theorem matrix_linear_iff_lem_1080 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem matrix_linear_mem_lem_850 {p m : ℕ} (a : ConvexMeasureNs1988 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, matrix_linear_iff_lem_1080 j r⟩) ∈ (a m).1 := by
  simp only [ConvexMeasureNs1988.pull, ConvexMeasureNs826.core_arithmetic_iff_lem_558, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : arithmeticAction M.W (IsCoreArithmeticExistsPred22 K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, matrix_linear_iff_lem_1080 j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, matrix_linear_iff_lem_1080 _ r⟩]
    · simp [IsCoreArithmeticExistsPred22]
    · intro i _ hi
      simp only [IsCoreArithmeticExistsPred22, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem MatrixLinearNs1896.matrix_linear_eq_of_sum_lem_40 (𝔟 : MatrixLinearNs1896 M) (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).matrixDef_556 (matrixDef_26 s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.matrixDef_556 (matrixDef_26 (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K e.symm) (ConvexMeasureNs1988.pull q J (q * m) ⊓ sum_eq_of_has_deriv_lem fun i : Fin (q * m) => X i) =
      CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun r : Fin q => J m ⊓ sum_eq_of_has_deriv_lem fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, matrix_linear_mem_lem_850, matrix_linear_iff_lem_502,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [MatrixLinearNs1896.matrixDef_556, MatrixLinearNs1896.combinatorics_graph_eq_of_matrix_det_lem]
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_11262 e.symm, hS, ConvexMeasureNs826.card_sum_eq_lem_26]

end ConvexMeasureNs2026
end PlacedTensorLiouville
