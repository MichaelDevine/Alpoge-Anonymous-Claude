module
public import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Matrix.MatrixSubmoduleRingHom6
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6798
open aux_sym_10033 AuxStruct26.Sub
variable {k : ℕ}

abbrev AuxNs5479 (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_sum_eq_lem_5 (R : Fin k → ℕ) : Fintype.card (AuxNs5479 R) = 2 * ∑ v, R v := by
  simp [AuxNs5479, Fintype.card_sigma, Finset.mul_sum]

def co (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (AuxNs5479 R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * matrixDef_277 (aux_sym_9587 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (AuxNs5479 R) := aux_sym_3244 fun i => (z i.1).step (R i.1 - i.2)

private theorem eq_of_matrix_lem_819 {ι κ : Type} (t : Matrix κ ι ℤ) : aux_sym_9362 K t = t.map (Int.castRingHom K) := rfl

theorem matrix_eq_of_det_lem_4 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    aux_sym_9362 K (trunc ℤ q e * matrixDef_277 g.adjugate e) = matrixDef_76 (aux_sym_9362 K g) q e := by
  have hinv : (matrixDef_277 (aux_sym_9362 K g) e)⁻¹ = aux_sym_9362 K (matrixDef_277 g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [eq_of_matrix_lem_819, eq_of_matrix_lem_819, ← eq_of_matrix_ring_hom_lem_38, ← Matrix.map_mul, ← eq_of_matrix_lem_552,
      Matrix.adjugate_mul, hg, one_smul, matrix_eq_lem_212, Matrix.map_one _ (map_zero _) (map_one _)]
  have h_step_49925 : aux_sym_9362 K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [aux_sym_9362, trunc]
  rw [matrixDef_76, hinv, eq_of_matrix_lem_819, Matrix.map_mul, ← eq_of_matrix_lem_819, ← eq_of_matrix_lem_819, h_step_49925]

variable (D : AuxStruct29 M k) {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrix_eq_of_det_lem_6 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (one : ∀ v, (aux_sym_9587 v).det = 1) (e : ℕ) :
    aux_sym_9362 K (co aux_sym_9587 D.R e) = Matrix.of fun i j => matrixDef_76 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← matrix_eq_of_det_lem_4 (one v)]
  rfl

theorem aux_eq_lem_5943 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (one : ∀ v, (aux_sym_9587 v).det = 1) (e : ℕ) :
    D.aux_decl_973 e = (lam D.z D.R).aux_sym_254 (aux_sym_9362 K (co aux_sym_9587 D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).aux_sym_254 (aux_sym_9362 K (co aux_sym_9587 D.R e))).1 ↔
      ∀ v, x ∈ ((aux_sym_640 (D.z v) (D.R v)).aux_sym_254 (matrixDef_76 (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [AuxStruct26.Sub.iff_of_matrix_lem, lam, aux_sym_640, aux_sym_10033.aux_iff_lem_857, Sigma.forall, aux_sym_47, LinearMap.coe_mk,
      AddHom.coe_mk, matrix_eq_of_det_lem_6 D hg one, Matrix.of_apply]
  rw [AuxStruct29.i_inf_eq_lem_3]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (aux_sym_640 (D.z w) (D.R w)).aux_sym_254 (matrixDef_76 (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem eq_of_det_lem_2 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (one : ∀ v, (aux_sym_9587 v).det = 1) {e : ℕ} (he : 2 * D.aux_sym_5734 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (aux_sym_9362 K (co aux_sym_9587 D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (matrix_sum_of_det_lem (M := M) D.g D.det D.aux_sym_6434 (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (AuxStruct26.Sub.map · ⊤) (matrix_eq_of_det_lem_6 D hg one _)
end Field

theorem coeff_le_of_poly_lem_32 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem coeff_le_of_poly_lem_46 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact coeff_le_of_poly_lem_32 ih ha hb i

theorem le_of_matrix_lem_189 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |matrixDef_277 g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := coeff_le_of_poly_lem_46 (p := 1 * polyMatrixDef_9 g 0 ^ (j : ℕ))
    (coeff_le_of_poly_lem_46 (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open aux_sym_279 hiding X
variable {A : aux_sym_279} (E : AuxNs3693 A k)
theorem aux_le_lem_6953 (v : Fin k) (i j : Fin 2) : |E.aux_sym_9587 v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.aux_sym_9587 v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [aux_sym_10033.AuxStruct29.aux_sym_5734] at hR
  by_contra! hH
  have hz : E.aux_sym_9587 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using aux_le_lem_6953 E 0 i j
  simpa [hz] using E.one 0

theorem aux_lem_4280 (e : ℕ) : matrixDef_16 (aux_sym_9362 ℚ (co E.aux_sym_9587 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := le_of_matrix_lem_189 (g := (E.aux_sym_9587 r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [aux_le_lem_6953 E r.1]) e
  have hint : |co E.aux_sym_9587 E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [aux_sym_9362] using (by exact_mod_cast hint : |((co E.aux_sym_9587 E.R e r j : ℤ) : ℝ)| ≤ _)

theorem aux_lem_21197 : A.AuxNs457 (lam E.z E.R) := aux_lem_25029 fun i => (E.fin i.1).2 _

theorem aux_eq_lem_3181 (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.auxDef_6224 P (E.z v)) E.R := by
  rw [lam, lam, aux_eq_lem_7621]
  rfl

theorem finset_sum_eq_lem_166 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem sum_eq_lem_392 (d : AuxNs273 A) (ν : AuxNs3 A) : d.logSumDef_23 ν (lam E.z E.R) = ∑ v, -d.aux_sym_7532 ν (E.z v) := by
  rw [lam, d.sum_eq_lem_880 ν (U := fun i : AuxNs5479 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.finset_sum_eq_lem_72 ν (E.fin v) (E.int v), neg_neg, finset_sum_eq_lem_166 (E.R v) fun a => d.logSumDef_23 ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.logSumDef_23 ν ((E.z v).step ((E.R v : ℝ) - j)))]

end AuxNs6798
end aux_sym_4249
