module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoeffSum2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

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

theorem mono_iff_lem_10 (D : Data2 M k) (v : Fin k) : Monotone (convexMeasureDef_462 D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem matrix_linear_iff_lem_268 {D : Data2 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.polynomialRingsDef_1168 e).1 ↔ ∀ v, x ∈ (coeffSumDef_2 (D.g v) (convexMeasureDef_462 D v) e).1 := ConvexMeasureNs826.core_arithmetic_iff_lem_558

def matrixLinearDef_1106 (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs836 (D.z v) (R v)) : Data2 M k := { D with R := R, int := h }

theorem matrix_linear_exists_lem_222 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem matrix_linear_prop_lem_1324 {N : ConvexMeasureNs826.{0} K} (D : Data2 M k) (D' : Data2 N k) :
    ∃ R : Fin k → ℕ, (∀ v, ConvexMeasureNs836 (D.z v) (R v)) ∧ ∀ v, ConvexMeasureNs836 (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem matrix_linear_eq_lem_4278 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (core_arithmetic_eq_lem_15176 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.polynomialRingsDef_1168 (e + 1) = (D.polynomialRingsDef_1168 e).map (matrixDef_328 (D.g v 0 0) (D.g v 0 1) e) := by
  have node : coeffSumDef_2 (D'.g v) (convexMeasureDef_462 D' v) (e + 1) =
      (coeffSumDef_2 (D.g v) (convexMeasureDef_462 D v) e).map (matrixDef_328 (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine matrix_linear_eq_lem_2616 ?_ (fun j => ?_) e
    · simpa [convexMeasureDef_462, hz, core_arithmetic_eq_lem_15176] using (D.int v).2.2
    · simp [convexMeasureDef_462, hz, core_arithmetic_eq_lem_15176]
  have other : ∀ w ≠ v, (coeffSumDef_2 (D'.g w) (convexMeasureDef_462 D' w) (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 (D.g v 0 0) (D.g v 0 1) e) =
      coeffSumDef_2 (D.g w) (convexMeasureDef_462 D w) e := fun w h => by
    have : convexMeasureDef_462 D' w = convexMeasureDef_462 D w := funext fun j => by rw [convexMeasureDef_462, convexMeasureDef_462, hz, hw w h]
    rw [hg, this, matrix_linear_eq_of_det_mono_lem_4 (D.det w) (D.IsMatrixLePred24 h) (mono_iff_lem_10 D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (matrix_linear_iff_lem_268.1 hx v)
    refine ⟨y, matrix_linear_iff_lem_268.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (matrix_linear_iff_lem_268.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine matrix_linear_iff_lem_268.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, matrix_linear_iff_lem_268.1 hy w, rfl⟩, (other w h).ge (matrix_linear_iff_lem_268.1 hy w)]

variable [Infinite K]

theorem matrix_linear_iff_lem_988 {D : Data2 M k} {e : ℕ} {𝔟 : MatrixLinearNs1896 M} : D.matrixLinearDef_1052 e ≤ 𝔟 ↔ D.polynomialRingsDef_1168 e ≤ 𝔟.b e :=
  ⟨fun h => (D.matrix_linear_ne_zero_lem_210 le_rfl).trans (h e), D.matrix_linear_le_lem_382⟩

theorem matrix_linear_ne_lem_22 {D : Data2 M k} {D' : Data2 M k'} {e : ℕ} (h : D'.polynomialRingsDef_1168 e = D.polynomialRingsDef_1168 e) : D'.matrixLinearDef_1052 e = D.matrixLinearDef_1052 e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [matrix_linear_iff_lem_988, matrix_linear_iff_lem_988, h]

private theorem matrix_linear_eq_lem_3312 {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (core_arithmetic_eq_lem_15176 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + 1) (a : ℝ) :
    D'.matrixLinearDef_38.step a = D.matrixLinearDef_38.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.matrixLinearDef_1052 (D'.IsArtinGaloisLtPred2 a) = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)
  obtain h | ⟨h, h'⟩ : D'.IsArtinGaloisLtPred2 a = D.IsArtinGaloisLtPred2 a + 1 ∨ D'.IsArtinGaloisLtPred2 a = 0 ∧ D.IsArtinGaloisLtPred2 a = 0 := by
    simp only [Data2.IsArtinGaloisLtPred2, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, matrix_linear_iff_lem_988, matrix_linear_iff_lem_988, matrix_linear_eq_lem_4278 hg hz core_arithmetic_eq_lem_15176 hw, matrix_iff_lem_18, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact matrix_linear_ne_lem_22 (Sub.matrix_linear_eq_lem_11300 _ _)

private theorem matrix_linear_le_lem_1580 {D' : Data2 M k} (a : ℝ) (n : ℕ) : ∀ D : Data2 M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + n → D'.matrixLinearDef_38.step a = D.matrixLinearDef_38.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [matrix_linear_exists_lem_222 hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := matrixLinearDef_1106 D _ fun w => (D.int w).mono (up w)
    have sum : D₁.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + 1 := by simp [D₁, matrixLinearDef_1106, Data2.PolynomialRingsNs1248, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (matrix_linear_eq_lem_3312 (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, matrixLinearDef_1106]) (fun w h => by simp [D₁, matrixLinearDef_1106, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, matrixLinearDef_1106] using core_arithmetic_eq_lem_15176
    · simpa [D₁, matrixLinearDef_1106, h] using le w

theorem matrix_linear_eq_lem_11228 (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs836 (D.z v) (R v)) (a : ℝ) :
    (matrixLinearDef_1106 D R h).matrixLinearDef_38.step a = D.matrixLinearDef_38.step a := by
  have up : ∀ {D D' : Data2 M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.matrixLinearDef_38.step a = D.matrixLinearDef_38.step a :=
    fun hg hz le => matrix_linear_le_lem_1580 a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, ConvexMeasureNs836 (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := matrixLinearDef_1106 D _ int) (D := matrixLinearDef_1106 D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem matrix_linear_eq_lem_8952 (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs836 (D.z v) (R v)) (p : K × K) :
    (matrixLinearDef_1106 D R h).matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p :=
  FilteredRingGrading.ext (funext fun a => congrArg (MatrixLinearNs1896.convex_measure_eq_lem_120 · p) (matrix_linear_eq_lem_11228 D R h a))

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
