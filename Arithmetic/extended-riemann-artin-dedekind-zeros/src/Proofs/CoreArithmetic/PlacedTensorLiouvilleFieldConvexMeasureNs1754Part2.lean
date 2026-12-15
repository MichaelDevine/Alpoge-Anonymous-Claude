module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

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
  simp [ConvexMeasureNs1754, Fintype.card_sigma, Finset.mul_sum]

def co (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (ConvexMeasureNs1754 R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * matrixDef_736 (submoduleZmodDef_2 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (ConvexMeasureNs1754 R) := sum_eq_of_has_deriv_lem fun i => (z i.1).step (R i.1 - i.2)

private theorem matrix_det_eq_lem_320 {ι κ : Type} (t : Matrix κ ι ℤ) : matrixMatrixDef_262 K t = t.map (Int.castRingHom K) := rfl

theorem core_arithmetic_eq_of_matrix_det_lem_26 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    matrixMatrixDef_262 K (trunc ℤ q e * matrixDef_736 g.adjugate e) = matrixMatrixDef_86 (matrixMatrixDef_262 K g) q e := by
  have hinv : (matrixDef_736 (matrixMatrixDef_262 K g) e)⁻¹ = matrixMatrixDef_262 K (matrixDef_736 g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [matrix_det_eq_lem_320, matrix_det_eq_lem_320, ← polynomial_rings_eq_of_matrix_lem_174, ← Matrix.map_mul, ← polynomial_rings_eq_of_matrix_lem_104,
      Matrix.adjugate_mul, hg, one_smul, matrix_det_coeff_ne_zero_lem, Matrix.map_one _ (map_zero _) (map_one _)]
  have h_step_hyp_56414 : matrixMatrixDef_262 K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [matrixMatrixDef_262, trunc]
  rw [matrixMatrixDef_86, hinv, matrix_det_eq_lem_320, Matrix.map_mul, ← matrix_det_eq_lem_320, ← matrix_det_eq_lem_320, h_step_hyp_56414]

variable (D : Data2 M k) {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrix_eq_of_det_lem_12 (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (one : ∀ v, (submoduleZmodDef_2 v).det = 1) (e : ℕ) :
    matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e) = Matrix.of fun i j => matrixMatrixDef_86 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← core_arithmetic_eq_of_matrix_det_lem_26 (one v)]
  rfl

theorem core_arithmetic_eq_of_det_lem_14 (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (one : ∀ v, (submoduleZmodDef_2 v).det = 1) (e : ℕ) :
    D.polynomialRingsDef_1168 e = (lam D.z D.R).tensorLiouvilleDef_10 (matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).tensorLiouvilleDef_10 (matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e))).1 ↔
      ∀ v, x ∈ ((matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, lam, matrixDef_52, ConvexMeasureNs2026.matrix_linear_iff_lem_502, Sigma.forall, arithmeticAction, LinearMap.coe_mk,
      AddHom.coe_mk, matrix_eq_of_det_lem_12 D hg one, Matrix.of_apply]
  rw [Data2.det_eq_lem_26]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (matrixDef_52 (D.z w) (D.R w)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem core_arithmetic_eq_of_det_lem (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (one : ∀ v, (submoduleZmodDef_2 v).det = 1) {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (matrixMatrixDef_262 K (co submoduleZmodDef_2 D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (matrix_sum_prop_of_det_lem (M := M) D.g D.det D.IsMatrixLePred24 (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (CoreArithmeticNs170.Sub.map · ⊤) (matrix_eq_of_det_lem_12 D hg one _)
end Field

theorem coeff_abs_le_lem_50 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem coeff_abs_le_lem_66 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact coeff_abs_le_lem_50 ih ha hb i

theorem abs_le_of_matrix_lem_42 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |matrixDef_736 g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := coeff_abs_le_lem_66 (p := 1 * matrixMatrixDef_274 g 0 ^ (j : ℕ))
    (coeff_abs_le_lem_66 (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open MatrixLinearNs110 hiding X
variable {A : MatrixLinearNs110} (E : WittSubspaceNs624 A k)
theorem abs_le_lem_1558 (v : Fin k) (i j : Fin 2) : |E.submoduleZmodDef_2 v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248] at hR
  by_contra! hH
  have hz : E.submoduleZmodDef_2 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using abs_le_lem_1558 E 0 i j
  simpa [hz] using E.one 0

theorem abs_le_lem_298 (e : ℕ) : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (co E.submoduleZmodDef_2 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := abs_le_of_matrix_lem_42 (g := (E.submoduleZmodDef_2 r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [abs_le_lem_1558 E r.1]) e
  have hint : |co E.submoduleZmodDef_2 E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [matrixMatrixDef_262] using (by exact_mod_cast hint : |((co E.submoduleZmodDef_2 E.R e r j : ℤ) : ℝ)| ≤ _)

theorem prime_eq_lem_166 : A.ConvexMeasureNs104 (lam E.z E.R) := matrix_linear_prop_lem_1896 fun i => (E.fin i.1).2 _

theorem sum_mem_of_prime_lem_8 (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.primeDef_126 P (E.z v)) E.R := by
  rw [lam, lam, witt_subspace_eq_lem_1636]
  rfl

theorem sum_mem_lem_2178 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem sum_eq_lem_1138 (d : ConvexMeasureNs62 A) (ν : ConvexMeasureNs A) : d.logSumDef_18 ν (lam E.z E.R) = ∑ v, -d.logSumDef_14 ν (E.z v) := by
  rw [lam, d.sum_eq_lem_2464 ν (U := fun i : ConvexMeasureNs1754 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.sum_mem_lem_882 ν (E.fin v) (E.int v), neg_neg, sum_mem_lem_2178 (E.R v) fun a => d.logSumDef_18 ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.logSumDef_18 ν ((E.z v).step ((E.R v : ℝ) - j)))]

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
