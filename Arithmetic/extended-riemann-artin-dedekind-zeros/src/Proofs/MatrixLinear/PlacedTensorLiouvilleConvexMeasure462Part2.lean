module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoeffSum2Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace MatrixLinearNs2790
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k k' : ℕ}

def convexMeasureDef_462 (D : Data2 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem mono_iff_lem_10 (D : Data2 M k) (v : Fin k) : Monotone (convexMeasureDef_462 D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem matrix_linear_iff_lem_268 {D : Data2 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.polynomialRingsDef_1168 e).1 ↔ ∀ v, x ∈ (coeffSumDef_2 (D.g v) (convexMeasureDef_462 D v) e).1 :=
  ConvexMeasureNs826.core_arithmetic_iff_lem_558 (S := fun v => coeffSumDef_2 (D.g v) (convexMeasureDef_462 D v) e)

def matrixLinearDef_1106 (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs836 (D.z v) (R v)) :
    Data2 M k := { D with R := R, int := h }

theorem matrix_linear_exists_lem_222 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem convex_measure_le_lem_3570 {N : ConvexMeasureNs826.{0} K} {z : N.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (hR : R ≤ R') :
    ConvexMeasureNs836 z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem matrix_linear_prop_lem_1324 {N : ConvexMeasureNs826.{0} K} (D : Data2 M k) (D' : Data2 N k) :
    ∃ R : Fin k → ℕ, (∀ v, ConvexMeasureNs836 (D.z v) (R v)) ∧ ∀ v, ConvexMeasureNs836 (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => convex_measure_le_lem_3570 (D.int v) (le_max_left _ _),
    fun v => convex_measure_le_lem_3570 (D'.int v) (le_max_right _ _)⟩

theorem matrix_linear_eq_lem_4278 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (core_arithmetic_eq_lem_15176 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.polynomialRingsDef_1168 (e + 1) = (D.polynomialRingsDef_1168 e).map (matrixDef_328 (D.g v 0 0) (D.g v 0 1) e) := by
  have val_fld_5684 : ∀ w ≠ v, convexMeasureDef_462 D' w = convexMeasureDef_462 D w := fun w hw' =>
    funext fun j => by simp only [convexMeasureDef_462, hz, hw w hw']
  have abs_sum_le_lem_246 : convexMeasureDef_462 D' v 0 = ⊥ := by simpa [convexMeasureDef_462, hz, core_arithmetic_eq_lem_15176] using (D.int v).2.2
  have hvs : ∀ j, convexMeasureDef_462 D' v (j + 1) = convexMeasureDef_462 D v j := fun j => by simp [convexMeasureDef_462, hz, core_arithmetic_eq_lem_15176]
  have h_step_hyp_7254 := fun w (hw' : w ≠ v) => matrix_linear_eq_of_det_mono_lem_4 (D.det w) (D.IsMatrixLePred24 hw') (mono_iff_lem_10 D w) e
  have artin_galois_eq_lem_4258 := matrix_linear_eq_lem_2616 (g := D.g v) abs_sum_le_lem_246 hvs e
  ext x
  rw [matrix_linear_iff_lem_268, polynomial_rings_iff_lem_6]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := polynomial_rings_iff_lem_6.1 (artin_galois_eq_lem_4258 ▸ hg ▸ hx v)
    refine ⟨y, matrix_linear_iff_lem_268.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← h_step_hyp_7254 w hw', matrix_linear_iff_of_matrix_lem]; simpa only [hg, val_fld_5684 w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [artin_galois_eq_lem_4258]; exact ⟨y, matrix_linear_iff_lem_268.1 hy w, rfl⟩
    · rw [val_fld_5684 w hw', ← matrix_linear_iff_of_matrix_lem, h_step_hyp_7254 w hw']; exact matrix_linear_iff_lem_268.1 hy w

variable [Infinite K]

theorem matrix_linear_iff_lem_988 {D : Data2 M k} {e : ℕ} {𝔟 : MatrixLinearNs1896 M} : D.matrixLinearDef_1052 e ≤ 𝔟 ↔ D.polynomialRingsDef_1168 e ≤ 𝔟.b e :=
  ⟨fun h => (D.matrix_linear_ne_zero_lem_210 le_rfl).trans (MatrixLinearNs1896.convex_measure_iff_lem.1 h e), D.matrix_linear_le_lem_382⟩

theorem matrix_linear_ne_lem_22 {D : Data2 M k} {D' : Data2 M k'} {e : ℕ} (h : D'.polynomialRingsDef_1168 e = D.polynomialRingsDef_1168 e) :
    D'.matrixLinearDef_1052 e = D.matrixLinearDef_1052 e :=
  le_antisymm (matrix_linear_iff_lem_988.2 (h ▸ matrix_linear_iff_lem_988.1 le_rfl))
    (matrix_linear_iff_lem_988.2 (h ▸ matrix_linear_iff_lem_988.1 le_rfl))

private theorem matrix_linear_eq_lem_3312 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (core_arithmetic_eq_lem_15176 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + 1) (a : ℝ) :
    D'.matrixLinearDef_38.step a = D.matrixLinearDef_38.step a := by
  show D'.matrixLinearDef_1052 (D'.IsArtinGaloisLtPred2 a) = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)
  have key : D'.IsArtinGaloisLtPred2 a = D.IsArtinGaloisLtPred2 a + 1 ∨ (D'.IsArtinGaloisLtPred2 a = 0 ∧ D.IsArtinGaloisLtPred2 a = 0) := by
    simp only [Data2.IsArtinGaloisLtPred2, hR]; push_cast; omega
  rcases key with hi | ⟨h0, h_deriv_hyp_28⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := matrix_linear_eq_lem_4278 hg hz core_arithmetic_eq_lem_15176 hw (D.IsArtinGaloisLtPred2 a)
    refine le_antisymm (matrix_linear_iff_lem_988.2 ?_) (matrix_linear_iff_lem_988.2 ?_)
    · rw [hG, matrix_iff_lem_18, (D.matrixLinearDef_1052 _).sat _ _ _ hl]; exact matrix_linear_iff_lem_988.1 le_rfl
    · rw [← (D'.matrixLinearDef_1052 _).sat _ _ _ hl, ← matrix_iff_lem_18, ← hG]; exact matrix_linear_iff_lem_988.1 le_rfl
  · rw [h0, h_deriv_hyp_28]
    exact MatrixLinearNs1896.ext (funext fun e' => (D'.matrix_linear_eq_lem_8132 e').trans (D.matrix_linear_eq_lem_8132 e').symm)

private theorem matrix_linear_le_lem_1580 (a : ℝ) {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.matrixLinearDef_38.step a = D.matrixLinearDef_38.step a := by
  obtain ⟨n, h_eq_hyp_1778⟩ : ∃ n, D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [matrix_linear_exists_lem_222 hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne h_eq_hyp_1778.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, core_arithmetic_eq_lem_15176⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [Data2.PolynomialRingsNs1248, h] at h_eq_hyp_1778; omega
    let D₁ := matrixLinearDef_1106 D (D.R + Pi.single v 1) fun w => convex_measure_le_lem_3570 (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + 1 := by simp [D₁, matrixLinearDef_1106, Data2.PolynomialRingsNs1248, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, matrixLinearDef_1106, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact matrix_linear_eq_lem_3312 (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, matrixLinearDef_1106])
      (fun w hw => by simp [D₁, matrixLinearDef_1106, hw]) e1 a

theorem matrix_linear_eq_lem_11228 (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs836 (D.z v) (R v)) (a : ℝ) :
    (matrixLinearDef_1106 D R h).matrixLinearDef_38.step a = D.matrixLinearDef_38.step a := by
  let E := matrixLinearDef_1106 D (fun v => max (D.R v) (R v)) fun v => convex_measure_le_lem_3570 (D.int v) (le_max_left _ _)
  rw [← matrix_linear_le_lem_1580 a (D := matrixLinearDef_1106 D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    matrix_linear_le_lem_1580 a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem matrix_linear_eq_lem_8952 (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs836 (D.z v) (R v)) (p : K × K) :
    (matrixLinearDef_1106 D R h).matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  unfold Data2.matrixLinearDef_38; congr 2; exact funext (matrix_linear_eq_lem_11228 D R h)

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
