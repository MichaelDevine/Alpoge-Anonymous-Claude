module

public import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Matrix.MatrixLinearMapRingHom11
import Proofs.Matrix.MatrixEnnrealNnrealEq2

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
  simp [Finset.mul_sum]

def co (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (AuxNs5479 R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * matrixDef_277 (aux_sym_9587 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (AuxNs5479 R) := aux_sym_3244 fun i => (z i.1).step (R i.1 - i.2)

theorem matrix_eq_of_det_lem_4 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    aux_sym_9362 K (trunc ℤ q e * matrixDef_277 g.adjugate e) = matrixDef_76 (aux_sym_9362 K g) q e := by
  have inv : matrixDef_277 g.adjugate e * matrixDef_277 g e = 1 := by
    rw [← eq_of_matrix_lem_552, Matrix.mul_adjugate, hg, one_smul, matrix_eq_lem_212]
  have h_step_45950 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), eq_of_matrix_ring_hom_lem_38 _ g] at h_step_45950
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [matrixDef_76, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv h_step_45950).symm)

variable (D : AuxStruct29 M k) {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrix_eq_of_det_lem_6 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (one : ∀ v, (aux_sym_9587 v).det = 1) (e : ℕ) :
    aux_sym_9362 K (co aux_sym_9587 D.R e) = Matrix.of fun i j => matrixDef_76 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← matrix_eq_of_det_lem_4 (one i.1)]
  rfl

theorem aux_eq_lem_5943 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (one : ∀ v, (aux_sym_9587 v).det = 1) (e : ℕ) :
    D.aux_decl_973 e = (lam D.z D.R).aux_sym_254 (aux_sym_9362 K (co aux_sym_9587 D.R e)) := by
  refine aux_eq_lem_16641 fun x => ?_
  simp only [D.i_inf_eq_lem_3, matrix_eq_of_det_lem_6 D hg one, aux_sym_3844.i_inf_iff_lem_3, iff_of_matrix_lem, aux_sym_640, lam, aux_iff_lem_857, Sigma.forall]
  rfl

theorem eq_of_det_lem_2 (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (one : ∀ v, (aux_sym_9587 v).det = 1) {e : ℕ} (he : 2 * D.aux_sym_5734 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (aux_sym_9362 K (co aux_sym_9587 D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.aux_sym_5734, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [matrix_eq_of_det_lem_6 D hg one]
  exact (matrix_sum_of_det_lem D.g D.det D.aux_sym_6434 (fun v => 2 * D.R v) e).1
end Field

theorem coeff_le_of_poly_lem_32 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have aux_sym_4232 : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem coeff_le_of_poly_lem_46 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact coeff_le_of_poly_lem_32 ih ha hb i

theorem le_of_matrix_lem_189 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |matrixDef_277 g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeff_le_of_poly_lem_46 (coeff_le_of_poly_lem_46 one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open aux_sym_279 hiding X
variable {A : aux_sym_279} (E : AuxNs3693 A k)

theorem aux_le_lem_6953 (v : Fin k) (i j : Fin 2) : |E.aux_sym_9587 v i j| ≤ E.H := by
  have le : (E.aux_sym_9587 v i j).natAbs ≤ aux_sym_109 (E.aux_sym_9587 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.aux_sym_9587 v = 0 := by
    ext i j
    simpa [h] using aux_le_lem_6953 E v i j
  simpa [zero] using E.one v

theorem aux_lem_4280 (e : ℕ) : matrixDef_16 (aux_sym_9362 ℚ (co E.aux_sym_9587 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.aux_sym_9587 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using aux_le_lem_6953 E v _ _
  have int : |co E.aux_sym_9587 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using le_of_matrix_lem_189 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem aux_lem_21197 : A.AuxNs457 (lam E.z E.R) := aux_lem_25029 fun i => (E.fin i.1).2 _

theorem aux_eq_lem_3181 (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.auxDef_6224 P (E.z v)) E.R := aux_eq_lem_7621 P _

theorem finset_sum_eq_lem_166 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_eq_lem_392 (d : AuxNs273 A) (ν : AuxNs3 A) : d.logSumDef_23 ν (lam E.z E.R) = ∑ v, -d.aux_sym_7532 ν (E.z v) := by
  rw [lam, d.sum_eq_lem_880 ν fun i : AuxNs5479 E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.finset_sum_eq_lem_72 ν (E.fin v) (E.int v), neg_neg, finset_sum_eq_lem_166 _ fun a => d.logSumDef_23 ν ((E.z v).step a),
    Finset.sum_range]

end AuxNs6798
end aux_sym_4249
