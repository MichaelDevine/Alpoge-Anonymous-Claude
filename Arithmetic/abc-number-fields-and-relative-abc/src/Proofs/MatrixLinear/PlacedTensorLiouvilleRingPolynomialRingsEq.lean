module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370
import Proofs.MatrixLinear.MatrixLinearOneNsOneSurjMatrixCard
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixEq276

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem polynomial_rings_eq_of_matrix_lem_174 (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrixDef_736 g e).map φ = matrixDef_736 (g.map φ) e := MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_174 φ g e
theorem matrix_linear_eq_lem_11462 (φ : A →+* B) (p : A × A) (e : ℕ) : (matrixDef_770 p e).map φ = matrixDef_770 (φ p.1, φ p.2) e := by
  ext u i
  simp [matrixDef_770]
theorem poly_matrix_coeff_eq_lem (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (matrixCoeffDef_6 q e e').map φ = matrixCoeffDef_6 (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, matrixCoeffDef_6, matrixCoeffDef_6, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem matrix_linear_eq_lem_4606 (φ : A →+* B) (α β : A) (e : ℕ) : (matrixDef_328 α β e).map φ = matrixDef_328 (φ α) (φ β) e := by
  ext i j
  simp [matrixDef_328, apply_ite φ]
theorem matrix_coeff_eq_lem_4 (α β : A) (e : ℕ) : matrixDef_328 α β e = matrixCoeffDef_6 (C α * X + C β) e (e + 1) := by
  ext i j
  rw [matrixCoeffDef_6, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, matrixDef_328]
theorem matrix_det_coeff_ne_zero_lem (e : ℕ) : matrixDef_736 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := MatrixLinearOneNs.matrix_det_coeff_ne_zero_lem e
theorem polynomial_rings_eq_of_matrix_lem_104 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    matrixDef_736 (g * γ) e = matrixDef_736 γ e * matrixDef_736 g e := MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_104 g γ e
theorem polynomial_rings_eq_of_matrix_lem_176 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : matrixDef_770 p e * matrixDef_736 γ e =
    matrixDef_770 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_176 γ p e
end Ring
theorem det_ne_zero_of_matrix_lem_50 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (matrixDef_736 g e).det ≠ 0 :=
  MatrixLinearOneNs.det_ne_zero_of_matrix_lem_50 hg e
theorem det_ne_zero_lem_108 (s : OnePoint K) : (matrixDef_26 s).det = 1 := by
  cases s <;> simp [matrixDef_26]
theorem convex_measure_ne_zero_lem_80 (s : OnePoint K) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  cases s <;> simp [IsConvexMeasureExistsPred2]
theorem matrix_linear_iff_lem_802 (s : OnePoint K) : matrixMatrixDef_62 (matrixDef_26 s) = IsConvexMeasureExistsPred2 s ∨ matrixMatrixDef_62 (matrixDef_26 s) = -IsConvexMeasureExistsPred2 s := by
  cases s <;> simp [matrixDef_26, matrixMatrixDef_62, IsConvexMeasureExistsPred2]
theorem matrix_linear_iff_lem_114 (v s : OnePoint K) :
    matrixDef_26 v 0 0 * (IsConvexMeasureExistsPred2 s).1 + matrixDef_26 v 0 1 * (IsConvexMeasureExistsPred2 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [matrixDef_26, IsConvexMeasureExistsPred2, add_neg_eq_zero, eq_comm]
theorem convex_measure_eq_zero_lem_962 {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • IsConvexMeasureExistsPred2 s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [IsConvexMeasureExistsPred2]⟩
  · exact ⟨(a / b : K), b, hb, by simp [IsConvexMeasureExistsPred2, mul_div_cancel₀ a hb]⟩
theorem convex_measure_eq_lem_1706 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (IsConvexMeasureExistsPred2 s).1 + γ 0 1 * (IsConvexMeasureExistsPred2 s).2, γ 1 0 * (IsConvexMeasureExistsPred2 s).1 + γ 1 1 * (IsConvexMeasureExistsPred2 s).2) = c • IsConvexMeasureExistsPred2 (γ • s) := by
  have diff_det_eq_of_matrix_lem_6 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => diff_det_eq_of_matrix_lem_6 (by simp [h, h']), by simp [IsConvexMeasureExistsPred2, h]⟩
    · exact ⟨γ 1 0, h, by simp [IsConvexMeasureExistsPred2, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => diff_det_eq_of_matrix_lem_6 ?_, by simp [IsConvexMeasureExistsPred2, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [IsConvexMeasureExistsPred2, mul_div_cancel₀ _ h]⟩
private theorem matrix_linear_eq_zero_of_nat_deg_lem {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (matrixCoeffDef_6 q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 x
  rw [MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 q hf] at hx
  rw [(mul_eq_zero.1 (MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_2 (f' := 0) (MatrixLinearOneNs.deg_lt_of_nat_deg_lem_4 hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem matrix_linear_prop_of_nat_deg_lem_2 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixCoeffDef_6 q e (e + m)) ⊥ = ⊥ :=
  CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_2 (matrix_linear_eq_zero_of_nat_deg_lem hq hm)
theorem matrix_linear_prop_lem_1500 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixDef_770 p (e + 1)) ⊥ = CoreArithmeticNs170.Sub.map (matrixDef_328 p.2 (-p.1) e) ⊤ := by
  have h₀ : matrixDef_770 p (e + 1) * matrixDef_328 p.2 (-p.1) e = 0 := by
    ext u j
    have h := MatrixLinearOneNs.artin_galois_mem_lem_24 p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, MatrixLinearOneNs.coeff_prop_of_sum_lem_16 p 1, MatrixLinearOneNs.coeff_prop_of_sum_lem_16 p e] at h
    rw [matrix_coeff_eq_lem_4]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_742 h₀ (MatrixLinearOneNs.matrix_linear_exists_of_matrix_surj_lem h₀ ?_ ?_ (by simp))
  · rw [matrix_coeff_eq_lem_4]
    refine matrix_linear_eq_zero_of_nat_deg_lem (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, matrixDef_770 p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [matrixDef_770] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [matrixDef_770, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / matrixDef_770 p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem matrix_sum_prop_of_det_lem {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => matrixMatrixDef_86 (g i.1) (q i.1) _ i.2 j
    CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) J ⊤ = ⊤ ∧
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) J ⊥ = CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have matrix_eq_zero_lem_168 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (matrixMatrixDef_86 (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have det_exists_lem_30 : ∀ x, J.mulVec x = 0 → ∃ y, (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 x
    obtain ⟨u, hu, rfl⟩ := MatrixLinearOneNs.diff_on_diff_prod_mem_lem_8 hg q IsMatrixLePred24 hf ((matrix_eq_zero_lem_168 _).1 hx)
    exact ⟨_, MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ hu _⟩
  refine ⟨CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_surj_lem (MatrixLinearOneNs.surj_prop_of_matrix_card_lem det_exists_lem_30 (by simp)),
    CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_742 ?_ det_exists_lem_30⟩
  ext i j
  exact congrFun ((matrix_eq_zero_lem_168 _).2 (MatrixLinearOneNs.sum_prod_eq_zero_of_deg_lem hg q (MatrixLinearOneNs.deg_lt_lem_30 j))) i

namespace ConvexMeasureNs412
variable (Λ : ConvexMeasureNs412 K)
theorem abs_eq_lem_736 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.matrix_linear_exists_of_poly_lem f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem abs_eq_lem_716 (f : ℕ) (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem matrix_linear_lt_lem_8 (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem 0 s = s := by
  cases s <;> rfl
@[simp] theorem abs_eq_lem_814 (f : ℕ) (s : OnePoint K) : (mvpoly_poly_eq_lem K).matrix_linear_exists_of_poly_lem f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem abs_eq_lem_1388 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.matrix_linear_exists_of_poly_lem (f + 1) s) = Λ.matrix_linear_exists_of_poly_lem f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem abs_eq_lem_1236 (f e : ℕ) (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem f (Λ.up e s) = Λ.up e (Λ.matrix_linear_exists_of_poly_lem f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem matrix_linear_lt_lem_428 (s : OnePoint K) : IsConvexMeasureExistsPred2 (Λ.up 1 s) = (Λ.φ (IsConvexMeasureExistsPred2 s).1, Λ.φ (IsConvexMeasureExistsPred2 s).2) := by
  cases s <;> simp [IsConvexMeasureExistsPred2, up]
end ConvexMeasureNs412
end ConvexMeasureNs2026
end PlacedTensorLiouville
