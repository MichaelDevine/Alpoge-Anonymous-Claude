module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open ConvexMeasureNs2026 CoreArithmeticNs170.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem coeff_dvd_lem (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem coeff_le_lem_176 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ matrixDef_736 g e i j := by
  unfold matrixDef_736 matrixMatrixDef_274
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (coeff_dvd_lem _ _ _ _)

theorem matrix_linear_eq_zero_of_matrix_lem_84 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : matrixDef_736 g e i j = 0 := by
  have hdvd := coeff_le_lem_176 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem matrix_linear_eq_lem_1254 (a c : A) (j i : Fin e) :
    matrixDef_736 !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [matrixDef_736, matrixMatrixDef_274]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def deriv_sum_eq_of_mvpoly_poly_lem_4 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * matrixDef_736 !![1, a; 0, c] e

private theorem matrix_le_lem_150 {q : ℕ} (h : q ≤ e) : trunc A q e = IsCoreArithmeticExistsPred526 A (Fin.castLE h) := by
  ext j i
  simp only [trunc, IsCoreArithmeticExistsPred526, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem matrix_linear_eq_of_matrix_lem_220 {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [matrix_le_lem_150 h, Matrix.mul_apply, IsCoreArithmeticExistsPred526]

theorem matrix_linear_eq_lem_218 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    deriv_sum_eq_of_mvpoly_poly_lem_4 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_matrix_lem_220 h, matrix_linear_eq_lem_1254]
  rfl

theorem matrix_linear_le_lem_2068 {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    matrixMatrixDef_262 ℚ (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℤ) c q e) = deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℚ) c q e := by
  ext j i
  simp [matrixMatrixDef_262, matrix_linear_eq_lem_218 h]

theorem matrix_linear_dvd_lem_18 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (deriv_sum_eq_of_mvpoly_poly_lem_4 a c q e * matrixDef_736 g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4, Matrix.mul_assoc, ← polynomial_rings_eq_of_matrix_lem_104, matrix_linear_eq_of_matrix_lem_220 h, ← hg]
  exact coeff_le_lem_176 (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_le_of_matrix_lem_80 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (sum_eq_of_has_deriv_lem U).map t ≤ sum_eq_of_has_deriv_lem V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 V _).2 fun k => ?_
  simp only [matrix_sum_iff_lem_12]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((matrix_linear_iff_lem_502 U x).1 hx i))

def mvpoly_poly_tot_deg_exists_lem (z : M.F) (R e : ℕ) : M.Sub (Fin e) := sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j)
def coreArithmeticDef_22 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (mvpoly_poly_tot_deg_exists_lem z R e).map (matrixDef_736 g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem det_ne_zero_lem_146 : coreArithmeticDef_22 1 z R e = mvpoly_poly_tot_deg_exists_lem z R e := by
  simp [coreArithmeticDef_22, matrix_det_coeff_ne_zero_lem]

theorem combinatorics_graph_le_lem_3190 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    coreArithmeticDef_22 g' z R e ≤ coreArithmeticDef_22 g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold coreArithmeticDef_22
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), polynomial_rings_eq_of_matrix_lem_104,
    ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_linear_le_of_matrix_lem_80 fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (matrix_linear_eq_zero_of_matrix_lem_84 hτ hlt))) _))

theorem matrix_linear_eq_of_det_lem_42 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    coreArithmeticDef_22 g' z R e = coreArithmeticDef_22 g z R e :=
  le_antisymm (combinatorics_graph_le_lem_3190 hg h) (combinatorics_graph_le_lem_3190 hg' (by linear_combination -h))

theorem matrix_le_of_det_lem (hγ : γ.det ≠ 0) : (coreArithmeticDef_22 (g * γ) z R e).tensorLiouvilleDef_10 (matrixDef_736 γ e) = coreArithmeticDef_22 g z R e := by
  have hu : IsUnit (matrixDef_736 γ e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hγ e)
  unfold coreArithmeticDef_22
  rw [polynomial_rings_eq_of_matrix_lem_104, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, Matrix.nonsing_inv_mul _ hu, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]

theorem matrix_linear_eq_lem_1714 (hz : ConvexMeasureNs836 z R) (he : 2 * R ≤ e) :
    mvpoly_poly_tot_deg_exists_lem z R e = (matrixDef_52 z R).tensorLiouvilleDef_10 (trunc K (2 * R) e) := by
  ext x
  rw [matrix_le_lem_150 he, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, matrixDef_52, matrix_linear_iff_lem_502, mvpoly_poly_tot_deg_exists_lem, matrix_linear_iff_lem_502]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem matrix_linear_eq_of_det_lem_20 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : ConvexMeasureNs836 z R) (he : 2 * R ≤ e) :
    coreArithmeticDef_22 g z R e = (matrixDef_52 z R).tensorLiouvilleDef_10 (deriv_sum_eq_of_mvpoly_poly_lem_4 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have diff_det_eq_of_matrix_lem_6 : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4, ← matrix_le_of_det_lem (g := g) hγ, matrix_linear_eq_of_det_lem_42 (g := 1) (by simp) diff_det_eq_of_matrix_lem_6 (by rw [h0]; simp),
    det_ne_zero_lem_146, matrix_linear_eq_lem_1714 hz he, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]

variable {k : ℕ} {D D' : Data2 M k}

theorem core_arithmetic_eq_of_det_lem_14 (D : Data2 M k) (e : ℕ) : D.polynomialRingsDef_1168 e = ⨅ v, coreArithmeticDef_22 (D.g v) (D.z v) (D.R v) e := rfl

theorem matrix_linear_eq_lem_13708 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.polynomialRingsDef_1168 e = D.polynomialRingsDef_1168 e := by
  rw [core_arithmetic_eq_of_det_lem_14, core_arithmetic_eq_of_det_lem_14, hz, hR]
  exact iInf_congr fun v => matrix_linear_eq_of_det_lem_42 (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem matrix_linear_eq_lem_2074 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.MatrixLinearNs2764 p) : D'.MatrixLinearNs2764 p ∧ D'.convex_measure_eq_lem_120 p = D.convex_measure_eq_lem_120 p := by
  have hoff : D'.MatrixLinearNs2764 p :=
    ⟨hp.1, fun v => by simpa only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.IsArtinGaloisLtPred2 = D.IsArtinGaloisLtPred2 := funext fun a => by simp only [Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, hR]
  refine ⟨hoff, FilteredRingGrading.ext (funext fun a => ?_)⟩
  rw [D'.matrix_linear_eq_lem_7882 hoff, D.matrix_linear_eq_lem_7882 hp, hidx, matrix_linear_eq_lem_13708 hg hz hR]

theorem matrix_linear_eq_lem_2078 (D : Data2 M (k + 1)) (D₀ : Data2 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.polynomialRingsDef_1168 e = D₀.polynomialRingsDef_1168 e ⊓ coreArithmeticDef_22 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, coreArithmeticDef_22 (D₀.g v) (D₀.z v) (D₀.R v) e =
      coreArithmeticDef_22 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact matrix_linear_eq_of_det_lem_42 (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [core_arithmetic_eq_of_det_lem_14, core_arithmetic_eq_of_det_lem_14]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem sum_eq_lem_800 (D : Data2 M k) (he : 2 * D.PolynomialRingsNs1248 ≤ e) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) = (e - 2 * D.PolynomialRingsNs1248) * M.mass_2 + ∑ v, ((D.z v).integrable_integral_eq_of_tendsto_lem + D.R v * M.mass_2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.sum_eq_lem_2284 d]
  push_cast
  ring

theorem matrix_linear_eq_lem_3582 (hz : ConvexMeasureNs836 z R) : ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_52 z R) = z.integrable_integral_eq_of_tendsto_lem + R * M.mass_2 := by
  rw [hz.integral_eq_lem_234, matrixDef_52, sum_eq_lem_2432, Finset.sum_range]

end CoreArithmeticNs1568
end PlacedTensorLiouville
