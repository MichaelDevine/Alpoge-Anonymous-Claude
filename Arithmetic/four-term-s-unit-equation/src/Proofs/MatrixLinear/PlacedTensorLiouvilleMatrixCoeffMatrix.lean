module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearEq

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
  rw [matrixMatrixDef_274, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem matrix_linear_eq_lem_4592 (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * matrixDef_736 u e = IsMatrixCoeffMatrixEqZeroPred u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, matrixDef_736, IsMatrixCoeffMatrixEqZeroPred]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [matrixDef_736, coeff_le_lem_144 hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem matrix_det_coeff_ne_zero_lem_4 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (IsMatrixCoeffMatrixEqZeroPred u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [IsMatrixCoeffMatrixEqZeroPred, coeff_le_lem_144 hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [IsMatrixCoeffMatrixEqZeroPred, coeff_le_lem_144 hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [matrixMatrixDef_274] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem matrix_linear_eq_of_mono_lem_12 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (sum_eq_of_has_deriv_lem fun i : Fin q => X i).map (IsMatrixCoeffMatrixEqZeroPred u q e) ≤ sum_eq_of_has_deriv_lem fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W (IsMatrixCoeffMatrixEqZeroPred u q e) x i) = ∑ j, IsMatrixCoeffMatrixEqZeroPred u q e i j • fun _ : Unit => x j := by
    funext _
    simp [matrix_sum_iff_lem_12]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((matrix_linear_iff_lem_502 _ _).1 hx j))
  · rw [IsMatrixCoeffMatrixEqZeroPred, coeff_le_lem_144 hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem matrix_linear_le_of_matrix_det_lem_18 (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.matrixDef_556 (u * g) q X ≤ 𝔟.matrixDef_556 g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.mono_eq_lem_88 hg' q
  rw [MatrixLinearNs1896.matrixDef_556, inf_comm, MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le]
  refine (CoreArithmeticExtendNs4.convex_measure_eq_lem_2968 (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (IsMatrixCoeffMatrixEqZeroPred u q (max e q)) ⊥ = ⊥ :=
    core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul _ (matrix_det_coeff_ne_zero_lem_4 hu hd q _).isUnit)
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.core_arithmetic_prop_of_matrix_lem_88 ker, MatrixLinearNs1896.matrixDef_556, inf_comm (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)]
  refine ConvexMeasureNs2062.convex_measure_le_lem_2072 ((matrix_le_lem _ _ _).trans (inf_le_inf (matrix_linear_eq_of_mono_lem_12 hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.matrix_eq_lem_46, ← matrix_linear_eq_lem_4592 hu (le_max_right e q), ← Sub.matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_104, ← Sub.submodule_matrix_abs_lt_lem]
  exact Sub.matrix_le_lem_6 _ (matrix_le_lem_4 _ _)

private theorem matrix_linear_le_of_matrix_det_lem_14 (𝔟 : MatrixLinearNs1896 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_556 g' q X ≤ 𝔟.matrixDef_556 g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact matrix_linear_le_of_matrix_det_lem_18 𝔟 hg hu hd q hX

theorem MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_142 (𝔟 : MatrixLinearNs1896 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_556 g' q X = 𝔟.matrixDef_556 g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (matrix_linear_le_of_matrix_det_lem_14 𝔟 hg hg' h q hX)
    (matrix_linear_le_of_matrix_det_lem_14 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end CoreArithmeticNs1118

theorem matrix_linear_eq_lem_12868 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (sum_eq_of_has_deriv_lem A) = sum_eq_of_has_deriv_lem (M := N) fun j => φ.app Unit (A j) := by
  simp only [sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf, φ.matrix_linear_le_lem_2032]
  exact congrArg _ (funext fun j => φ.matrix_fld_26 _ _)

theorem MatrixLinearNs1896.matrix_linear_prop_lem_1738 (𝔟 : MatrixLinearNs1896 M) {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).matrixDef_556 g q (fun i => φ.app Unit (X i)) = 𝔟.matrixDef_556 g q X := by
  rw [MatrixLinearNs1896.matrixDef_556, MatrixLinearNs1896.matrixDef_556, 𝔟.convex_measure_iff_of_matrix_lem_10 φ hφ, ← matrix_linear_eq_lem_12868 φ fun i : Fin q => X i, ← φ.matrix_linear_eq_lem_1646, convex_measure_eq_lem_4046 φ hφ]

private theorem matrix_linear_iff_lem_1080 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem matrix_linear_mem_lem_850 {p m : ℕ} (a : ConvexMeasureNs1988 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, matrix_linear_iff_lem_1080 j r⟩) ∈ (a m).1 := by
  rw [ConvexMeasureNs1988.pull, ConvexMeasureNs826.core_arithmetic_iff_lem_558]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, matrix_linear_iff_lem_1080 j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [matrix_linear_eq_of_matrix_lem_370 (fun j => ⟨p * j + r, matrix_linear_iff_lem_1080 j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem MatrixLinearNs1896.matrix_linear_eq_of_sum_lem_40 (𝔟 : MatrixLinearNs1896 M) (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).matrixDef_556 (matrixDef_26 s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.matrixDef_556 (matrixDef_26 (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, matrix_linear_iff_lem_1080 j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [MatrixLinearNs1896.matrixDef_556]
  rw [← ConvexMeasureNs826.card_sum_eq_lem_26, ← ConvexMeasureNs826.core_arithmetic_eq_lem_11262 e, 𝔟.combinatorics_graph_eq_of_matrix_det_lem]
  congr 1
  refine submodule_iff_lem_212 fun x => ?_
  rw [matrix_linear_iff_lem_450, Sub.matrix_linear_iff_lem_6]
  simp only [Sub.matrix_linear_iff_lem_16, matrix_linear_mem_lem_850, matrix_linear_iff_lem_502, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, matrix_linear_iff_lem_1080 j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end ConvexMeasureNs2026
end PlacedTensorLiouville
