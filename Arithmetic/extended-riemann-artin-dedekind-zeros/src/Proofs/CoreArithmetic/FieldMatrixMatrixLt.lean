module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville ConvexMeasureNs2026 CoreArithmeticFieldNs48

variable {O : Type} [CommRing O] {k : ℕ}

def IsMatrixMatrixLtPred2 (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (ConvexMeasureNs1754 R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * matrixDef_736 (submoduleZmodDef_2 i.1).adjugate e) i.2 j

theorem core_arithmetic_lt_of_matrix_lem_2 {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem core_arithmetic_eq_lem_15880 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem core_arithmetic_eq_of_matrix_lem_496 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← core_arithmetic_eq_lem_15880 φ, ← Matrix.map_mul]
  rfl

theorem coeff_norm_le_lem_22 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem coeff_norm_le_lem_6 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact coeff_norm_le_lem_22 ih ha hb m

theorem norm_le_of_matrix_lem_42 {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖matrixDef_736 g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeff_norm_le_lem_6 (coeff_norm_le_lem_6 h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem matrix_eq_of_det_lem_6 {K : Type} [Field K] (φ : O →+* K) (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (submoduleZmodDef_2 v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (IsMatrixMatrixLtPred2 submoduleZmodDef_2 R e).map φ = Matrix.of fun i j => matrixMatrixDef_86 ((submoduleZmodDef_2 i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((submoduleZmodDef_2 i.1).map φ).det = 1 := by
    rw [show ((submoduleZmodDef_2 i.1).map φ).det = φ (submoduleZmodDef_2 i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (submoduleZmodDef_2 i.1).adjugate.map φ = ((submoduleZmodDef_2 i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : matrixDef_736 ((submoduleZmodDef_2 i.1).map φ).adjugate e = (matrixDef_736 ((submoduleZmodDef_2 i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← polynomial_rings_eq_of_matrix_lem_104, Matrix.mul_adjugate, hK, one_smul, matrix_det_coeff_ne_zero_lem]
  simp only [Matrix.map_apply, Matrix.of_apply, IsMatrixMatrixLtPred2, matrixMatrixDef_86]
  rw [core_arithmetic_eq_of_matrix_lem_496, polynomial_rings_eq_of_matrix_lem_174, hadj, hinv]

theorem core_arithmetic_eq_of_matrix_det_lem_38 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (φ : O →+* K) (D : Data2 M k)
    (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (submoduleZmodDef_2 v).map φ) (one : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (e : ℕ) : D.polynomialRingsDef_1168 e = (lam D.z D.R).tensorLiouvilleDef_10 ((IsMatrixMatrixLtPred2 submoduleZmodDef_2 D.R e).map φ) := by
  have artin_galois_le_lem_3434 : (IsMatrixMatrixLtPred2 submoduleZmodDef_2 D.R e).map φ = Matrix.of fun i j => matrixMatrixDef_86 (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [matrix_eq_of_det_lem_6 φ submoduleZmodDef_2 one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [artin_galois_le_lem_3434, D.det_eq_lem_26]
  simp only [matrixDef_52, lam, sum_eq_of_has_deriv_lem, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem _ _ _).trans ((congrArg (fun t => CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t _) ?_).trans
    (CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : ConvexMeasureNs1754 D.R) (fun b hb => by simp [hb])]
  simp

theorem norm_le_of_matrix_lem_18 (σ : O →+* ℂ) (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (submoduleZmodDef_2 v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : ConvexMeasureNs1754 R) (j : Fin e) :
    ‖σ (IsMatrixMatrixLtPred2 submoduleZmodDef_2 R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [IsMatrixMatrixLtPred2]
  rw [core_arithmetic_eq_of_matrix_lem_496, polynomial_rings_eq_of_matrix_lem_174, core_arithmetic_lt_of_matrix_lem_2]
  split_ifs with hi
  · refine norm_le_of_matrix_lem_42 (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem core_arithmetic_le_of_matrix_lem_70 {L : Type} [Field L] [NumberField L] (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : ConvexMeasureNs1754 R)
    (j : Fin e) : NumberField.house ((IsMatrixMatrixLtPred2 submoduleZmodDef_2 R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact norm_le_of_matrix_lem_18 (τ.comp (algebraMap (𝓞 L) L)) submoduleZmodDef_2
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end AnalyticZeroFree.Field
