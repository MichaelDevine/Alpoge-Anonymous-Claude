module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticFieldNs48
open ConvexMeasureNs2026 CoreArithmeticNs170.Sub
variable {k : ℕ}

abbrev ConvexMeasureNs1754 (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem matrix_card_sum_eq_lem (R : Fin k → ℕ) : Fintype.card (ConvexMeasureNs1754 R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (ConvexMeasureNs1754 R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * matrixDef_736 (submoduleZmodDef_2 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (ConvexMeasureNs1754 R) := sum_eq_of_has_deriv_lem fun i => (z i.1).step (R i.1 - i.2)

theorem core_arithmetic_eq_of_matrix_det_lem_26 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    matrixMatrixDef_262 K (trunc ℤ q e * matrixDef_736 g.adjugate e) = matrixMatrixDef_86 (matrixMatrixDef_262 K g) q e := by
  have inv : matrixDef_736 g.adjugate e * matrixDef_736 g e = 1 := by
    rw [← polynomial_rings_eq_of_matrix_lem_104, Matrix.mul_adjugate, hg, one_smul, matrix_det_coeff_ne_zero_lem]
  have h_eq_hyp_7994 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), polynomial_rings_eq_of_matrix_lem_174 _ g] at h_eq_hyp_7994
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [matrixMatrixDef_86, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv h_eq_hyp_7994).symm)

variable (D : Data2 M k) {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrix_eq_of_det_lem_12 (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (one : ∀ v, (submoduleZmodDef_2 v).det = 1) (e : ℕ) :
    matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e) = Matrix.of fun i j => matrixMatrixDef_86 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← core_arithmetic_eq_of_matrix_det_lem_26 (one i.1)]
  rfl

theorem core_arithmetic_eq_of_det_lem_14 (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (one : ∀ v, (submoduleZmodDef_2 v).det = 1) (e : ℕ) :
    D.polynomialRingsDef_1168 e = (lam D.z D.R).tensorLiouvilleDef_10 (matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e)) := by
  refine submodule_iff_lem_212 fun x => ?_
  simp only [D.det_eq_lem_26, matrix_eq_of_det_lem_12 D hg one, ConvexMeasureNs826.core_arithmetic_iff_lem_558, matrix_linear_iff_of_matrix_lem, matrixDef_52, lam, matrix_linear_iff_lem_502, Sigma.forall]
  rfl

theorem core_arithmetic_eq_of_det_lem (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (one : ∀ v, (submoduleZmodDef_2 v).det = 1) {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.PolynomialRingsNs1248, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [matrix_eq_of_det_lem_12 D hg one]
  exact (matrix_sum_prop_of_det_lem D.g D.det D.IsMatrixLePred24 (fun v => 2 * D.R v) e).1
end Field

theorem coeff_abs_le_lem_50 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have IsIdealCardAbsExistsPred : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem coeff_abs_le_lem_66 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact coeff_abs_le_lem_50 ih ha hb i

theorem abs_le_of_matrix_lem_42 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |matrixDef_736 g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeff_abs_le_lem_66 (coeff_abs_le_lem_66 one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open MatrixLinearNs110 hiding X
variable {A : MatrixLinearNs110} (E : WittSubspaceNs624 A k)

theorem abs_le_lem_1558 (v : Fin k) (i j : Fin 2) : |E.submoduleZmodDef_2 v i j| ≤ E.H := by
  have le : (E.submoduleZmodDef_2 v i j).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    simpa [h] using abs_le_lem_1558 E v i j
  simpa [zero] using E.one v

theorem abs_le_lem_298 (e : ℕ) : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (co E.submoduleZmodDef_2 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.submoduleZmodDef_2 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_le_lem_1558 E v _ _
  have int : |co E.submoduleZmodDef_2 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using abs_le_of_matrix_lem_42 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem prime_eq_lem_166 : A.ConvexMeasureNs104 (lam E.z E.R) := matrix_linear_prop_lem_1896 fun i => (E.fin i.1).2 _

theorem sum_mem_of_prime_lem_8 (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.primeDef_126 P (E.z v)) E.R := witt_subspace_eq_lem_1636 P _

theorem sum_mem_lem_2178 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_eq_lem_1138 (d : ConvexMeasureNs62 A) (ν : ConvexMeasureNs A) : d.logSumDef_18 ν (lam E.z E.R) = ∑ v, -d.logSumDef_14 ν (E.z v) := by
  rw [lam, d.sum_eq_lem_2464 ν fun i : ConvexMeasureNs1754 E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.sum_mem_lem_882 ν (E.fin v) (E.int v), neg_neg, sum_mem_lem_2178 _ fun a => d.logSumDef_18 ν ((E.z v).step a),
    Finset.sum_range]

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
