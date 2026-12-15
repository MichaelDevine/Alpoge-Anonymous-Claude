module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262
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

theorem coeff_le_lem_176 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ matrixDef_736 g e i j := by
  rw [matrixDef_736, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [matrixMatrixDef_274, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem matrix_linear_eq_zero_of_matrix_lem_84 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : matrixDef_736 g e i j = 0 := by
  have := coeff_le_lem_176 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem matrix_linear_eq_lem_1254 (a c : A) (j i : Fin e) :
    matrixDef_736 !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : matrixMatrixDef_274 !![1, a; 0, c] 0 = X + C a := by simp [matrixMatrixDef_274]
  have l' : matrixMatrixDef_274 !![1, a; 0, c] 1 = C c := by simp [matrixMatrixDef_274]
  rw [matrixDef_736, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def deriv_sum_eq_of_mvpoly_poly_lem_4 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * matrixDef_736 !![1, a; 0, c] e

theorem matrix_linear_eq_of_matrix_lem_220 {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem matrix_linear_eq_lem_218 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    deriv_sum_eq_of_mvpoly_poly_lem_4 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_matrix_lem_220 h, matrix_linear_eq_lem_1254]
  rfl

theorem matrix_linear_le_lem_2068 {q : ℕ} (h : q ≤ e) (a c : ℕ) : matrixMatrixDef_262 ℚ (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℤ) c q e) = deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℚ) c q e := by
  ext j i
  simp [matrix_linear_eq_lem_218 h]

theorem matrix_linear_dvd_lem_18 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (deriv_sum_eq_of_mvpoly_poly_lem_4 a c q e * matrixDef_736 g e) j i := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4, Matrix.mul_assoc, ← polynomial_rings_eq_of_matrix_lem_104, matrix_linear_eq_of_matrix_lem_220 h]
  simpa [Matrix.mul_apply] using coeff_le_lem_176 (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_le_of_matrix_lem_80 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (sum_eq_of_has_deriv_lem U).map t ≤ sum_eq_of_has_deriv_lem V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [matrix_sum_iff_lem_12]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((matrix_linear_iff_lem_502 _ _).1 hx i))

def mvpoly_poly_tot_deg_exists_lem (z : M.F) (R e : ℕ) : M.Sub (Fin e) := sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j)
def coreArithmeticDef_22 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (mvpoly_poly_tot_deg_exists_lem z R e).map (matrixDef_736 g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem det_ne_zero_lem_146 : coreArithmeticDef_22 1 z R e = mvpoly_poly_tot_deg_exists_lem z R e := by rw [coreArithmeticDef_22, matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem combinatorics_graph_le_lem_3190 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : coreArithmeticDef_22 g' z R e ≤ coreArithmeticDef_22 g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [coreArithmeticDef_22, e₁, polynomial_rings_eq_of_matrix_lem_104, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  refine matrix_le_lem_6 _ (matrix_linear_le_of_matrix_lem_80 fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (matrix_linear_eq_zero_of_matrix_lem_84 e₂ hlt)

theorem matrix_linear_eq_of_det_lem_42 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    coreArithmeticDef_22 g' z R e = coreArithmeticDef_22 g z R e :=
  le_antisymm (combinatorics_graph_le_lem_3190 hg h) (combinatorics_graph_le_lem_3190 hg' (by linear_combination -h))

theorem matrix_le_of_det_lem (hγ : γ.det ≠ 0) : (coreArithmeticDef_22 (g * γ) z R e).tensorLiouvilleDef_10 (matrixDef_736 γ e) = coreArithmeticDef_22 g z R e := by
  rw [coreArithmeticDef_22, polynomial_rings_eq_of_matrix_lem_104, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ideal_eq_of_mvpoly_poly_lem,
    core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul _ (det_ne_zero_of_matrix_lem_50 hγ e).isUnit), sup_bot_eq, coreArithmeticDef_22]

theorem matrix_linear_eq_lem_1714 (hz : ConvexMeasureNs836 z R) (he : 2 * R ≤ e) : mvpoly_poly_tot_deg_exists_lem z R e = (matrixDef_52 z R).tensorLiouvilleDef_10 (trunc K (2 * R) e) := by
  have matrix_linear_eq_lem_8420 : ∀ x : Fin e → M.W, arithmeticAction M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    matrix_linear_eq_of_matrix_lem_370 _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine submodule_iff_lem_212 fun x => ?_
  rw [matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_8420, mvpoly_poly_tot_deg_exists_lem, matrixDef_52, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact submodule_iff_lem_4 _

theorem matrix_linear_eq_of_det_lem_20 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : ConvexMeasureNs836 z R)
    (he : 2 * R ≤ e) : coreArithmeticDef_22 g z R e = (matrixDef_52 z R).tensorLiouvilleDef_10 (deriv_sum_eq_of_mvpoly_poly_lem_4 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← matrix_le_of_det_lem hγ, deriv_sum_eq_of_mvpoly_poly_lem_4, ← submodule_matrix_abs_lt_lem, ← matrix_linear_eq_lem_1714 hz he, ← det_ne_zero_lem_146,
    matrix_linear_eq_of_det_lem_42 (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : Data2 M k}

theorem core_arithmetic_eq_of_det_lem_14 (D : Data2 M k) (e : ℕ) : D.polynomialRingsDef_1168 e = ⨅ v, coreArithmeticDef_22 (D.g v) (D.z v) (D.R v) e := rfl

theorem matrix_linear_eq_lem_13708 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.polynomialRingsDef_1168 e = D.polynomialRingsDef_1168 e := by
  rw [core_arithmetic_eq_of_det_lem_14, core_arithmetic_eq_of_det_lem_14, hz, hR]
  exact iInf_congr fun v => matrix_linear_eq_of_det_lem_42 (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem matrix_linear_eq_lem_2074 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.MatrixLinearNs2764 p) :
    D'.MatrixLinearNs2764 p ∧ D'.convex_measure_eq_lem_120 p = D.convex_measure_eq_lem_120 p := by
  have hp' : D'.MatrixLinearNs2764 p := ⟨hp.1, fun v => by rw [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg]; exact hp.2 v⟩
  refine ⟨hp', FilteredRingGrading.ext (funext fun a => ?_)⟩
  have idx : D'.IsArtinGaloisLtPred2 a = D.IsArtinGaloisLtPred2 a := by rw [Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, hR]; rfl
  rw [D'.matrix_linear_eq_lem_7882 hp', D.matrix_linear_eq_lem_7882 hp, matrix_linear_eq_lem_13708 hg hz hR, idx]

theorem matrix_linear_eq_lem_2078 (D : Data2 M (k + 1)) (D₀ : Data2 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.polynomialRingsDef_1168 e = D₀.polynomialRingsDef_1168 e ⊓ coreArithmeticDef_22 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have statement_type_bridge : ∀ v, coreArithmeticDef_22 (D₀.g v) (D₀.z v) (D₀.R v) e = coreArithmeticDef_22 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact matrix_linear_eq_of_det_lem_42 (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [core_arithmetic_eq_of_det_lem_14, core_arithmetic_eq_of_det_lem_14]
  simp only [statement_type_bridge]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem sum_eq_lem_800 (D : Data2 M k) (he : 2 * D.PolynomialRingsNs1248 ≤ e) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) = (e - 2 * D.PolynomialRingsNs1248) * M.mass_2 + ∑ v, ((D.z v).integrable_integral_eq_of_tendsto_lem + D.R v * M.mass_2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.sum_eq_lem_2284]
  push_cast
  ring

theorem matrix_linear_eq_lem_3582 (hz : ConvexMeasureNs836 z R) : ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_52 z R) = z.integrable_integral_eq_of_tendsto_lem + R * M.mass_2 := by
  rw [matrixDef_52, sum_eq_lem_2432, hz.integral_eq_lem_234, ← Fin.sum_univ_eq_sum_range fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i))]

end CoreArithmeticNs1568
end PlacedTensorLiouville
