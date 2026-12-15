module
public import Proofs.MatrixLinear.CoreArithmeticNs3454MatrixDetCoeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial

namespace MatrixLinearNs114

variable {k : Type} [Field k]

theorem coeff_nat_deg_sum_le_lem_18 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → k[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨natDegree_mul_le.trans (add_le_add ha' h1), by rw [coeff_mul_add_eq_of_natDegree_le ha' h1, h2]⟩

variable {m : ℕ}

def absDef_588 (B : Matrix (Fin m) (Fin m) k[X]) (i : Fin m) : ℕ :=
  Finset.univ.sup fun j => (B i j).natDegree

theorem nat_deg_le_of_matrix_lem (B : Matrix (Fin m) (Fin m) k[X]) (i j : Fin m) :
    (B i j).natDegree ≤ absDef_588 B i :=
  Finset.le_sup (f := fun j => (B i j).natDegree) (Finset.mem_univ j)

def IsMatrixDetCoeffLePred (B : Matrix (Fin m) (Fin m) k[X]) : Matrix (Fin m) (Fin m) k :=
  Matrix.of fun i j => (B i j).coeff (absDef_588 B i)

theorem det_coeff_le_of_matrix_lem_4 (B : Matrix (Fin m) (Fin m) k[X]) :
    B.det.natDegree ≤ ∑ i, absDef_588 B i ∧
      B.det.coeff (∑ i, absDef_588 B i) = (IsMatrixDetCoeffLePred B).det := by
  have h_abs_hyp_36 : ∀ σ : Equiv.Perm (Fin m), (∏ i, B (σ i) i).natDegree ≤ ∑ i, absDef_588 B i ∧
      (∏ i, B (σ i) i).coeff (∑ i, absDef_588 B i) = ∏ i, IsMatrixDetCoeffLePred B (σ i) i := by
    intro σ
    have h := coeff_nat_deg_sum_le_lem_18 Finset.univ (fun i => B (σ i) i) (fun i => absDef_588 B (σ i))
      fun i _ => nat_deg_le_of_matrix_lem B (σ i) i
    rw [Equiv.sum_comp σ (absDef_588 B)] at h
    simpa [IsMatrixDetCoeffLePred] using h
  rw [Matrix.det_apply, Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans (h_abs_hyp_36 σ).1, ?_⟩
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, coeff_smul, (h_abs_hyp_36 σ).2]

theorem matrix_det_sum_ne_zero_lem (B : Matrix (Fin m) (Fin m) k[X]) (hB : B.det ≠ 0)
    (hlt : B.det.natDegree < ∑ i, absDef_588 B i) :
    ∃ V : Matrix (Fin m) (Fin m) k[X], IsUnit V.det ∧ (V * B).det ≠ 0 ∧
      ∑ i, absDef_588 (V * B) i < ∑ i, absDef_588 B i := by
  classical
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (by rw [← (det_coeff_le_of_matrix_lem_4 B).2]; exact coeff_eq_zero_of_natDegree_lt hlt)
  have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hc0 (funext fun i => by simpa using h (Finset.mem_univ i))
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ (absDef_588 B) coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_1896 : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  set d := absDef_588 B with hd
  set w : Fin m → k[X] := fun i => C (c i) * X ^ (d i₀ - d i) with hw
  set r : Fin m → k[X] := ∑ i, w i • B i with hr
  have h_step_hyp_14024 : (1 : Matrix (Fin m) (Fin m) k[X]).updateRow i₀ w * B = B.updateRow i₀ r := by
    ext i j
    by_cases hi : i = i₀
    · subst hi
      simp [r, Matrix.mul_apply, Finset.sum_apply]
    · simp [hi, Matrix.mul_apply, Matrix.one_apply]
  have h_det_eq_hyp_14 : (B.updateRow i₀ r).det = C (c i₀) * B.det := by
    rw [hr, Matrix.det_updateRow_sum, hw]
    simp
  have h_abs_hyp_36 : ∀ j i, (w i * B i j).natDegree ≤ d i₀ ∧
      (w i * B i j).coeff (d i₀) = c i * IsMatrixDetCoeffLePred B i j := by
    intro j i
    by_cases hci : c i = 0
    · simp [hw, hci]
    have hdi : d i ≤ d i₀ := hmax i (by simp [hci])
    have hle : (B i j).natDegree ≤ d i := nat_deg_le_of_matrix_lem B i j
    refine ⟨?_, ?_⟩
    · refine natDegree_mul_le.trans ?_
      have : (w i).natDegree ≤ d i₀ - d i :=
        natDegree_mul_le.trans (by simp)
      omega
    · rw [hw, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hdi]
      rfl
  have artin_galois_le_lem_3434 : ∀ j, (r j).natDegree ≤ d i₀ ∧ (r j).coeff (d i₀) = 0 := by
    intro j
    have hrj : r j = ∑ i, w i * B i j := by simp [hr, Finset.sum_apply]
    rw [hrj]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => (h_abs_hyp_36 j i).1, ?_⟩
    rw [finsetSum_coeff, Finset.sum_congr rfl fun i _ => (h_abs_hyp_36 j i).2]
    simpa [Matrix.vecMul, dotProduct] using congrFun hc j
  have hpos : 0 < d i₀ := by
    by_contra h0
    have witt_subspace_eq_zero_lem_174 : r = 0 := funext fun j => by
      have h1 := artin_galois_le_lem_3434 j
      rw [eq_C_of_natDegree_le_zero (by omega : (r j).natDegree ≤ 0)]
      simpa [show d i₀ = 0 by omega] using h1.2
    have : (B.updateRow i₀ r).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => by simp [witt_subspace_eq_zero_lem_174]
    rw [h_det_eq_hyp_14] at this
    exact mul_ne_zero (C_ne_zero.mpr h_ne_zero_hyp_1896) hB this
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : absDef_588 (B.updateRow i₀ r) i₀ < d i₀ := by
    have hle : absDef_588 (B.updateRow i₀ r) i₀ ≤ d i₀ - 1 := by
      unfold absDef_588
      refine Finset.sup_le fun j _ => ?_
      simp only [Matrix.updateRow_self]
      by_cases hz : r j = 0
      · simp [hz]
      · have h1 := artin_galois_le_lem_3434 j
        have coeff_ne_zero_of_val_lem : (r j).natDegree ≠ d i₀ := fun h =>
          hz (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact h1.2))
        omega
    omega
  have h_eq_hyp_7768 : IsUnit (C (c i₀)) := isUnit_C.mpr (Ne.isUnit h_ne_zero_hyp_1896)
  refine ⟨(1 : Matrix (Fin m) (Fin m) k[X]).updateRow i₀ w, ?_, ?_, ?_⟩
  · have h := Matrix.det_mul ((1 : Matrix (Fin m) (Fin m) k[X]).updateRow i₀ w) B
    rw [h_step_hyp_14024, h_det_eq_hyp_14] at h
    rw [mul_right_cancel₀ hB h.symm]
    exact h_eq_hyp_7768
  · rw [h_step_hyp_14024, h_det_eq_hyp_14]
    exact mul_ne_zero h_eq_hyp_7768.ne_zero hB
  · rw [h_step_hyp_14024]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, polynomial_rings_le_of_mvpoly_poly_lem_152⟩
    by_cases hi : i = i₀
    · subst hi
      exact polynomial_rings_le_of_mvpoly_poly_lem_152.le
    · show absDef_588 _ i ≤ absDef_588 B i
      simp [absDef_588, Matrix.updateRow_ne hi]

theorem matrix_det_nat_deg_eq_lem (n : ℕ) (B : Matrix (Fin m) (Fin m) k[X]) (hB : B.det ≠ 0)
    (hn : ∑ i, absDef_588 B i = n) :
    ∃ U : Matrix (Fin m) (Fin m) k[X], IsUnit U.det ∧ (U * B).det.natDegree = ∑ i, absDef_588 (U * B) i := by
  induction n using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  rcases (det_coeff_le_of_matrix_lem_4 B).1.lt_or_eq with hlt | heq
  · obtain ⟨V, hV, h_step_hyp_14024, hlt'⟩ := matrix_det_sum_ne_zero_lem B hB hlt
    obtain ⟨U, hU, h_step_hyp_6948⟩ := ih _ (hn ▸ hlt') (V * B) h_step_hyp_14024 rfl
    exact ⟨U * V, by rw [Matrix.det_mul]; exact hU.mul hV, by rwa [Matrix.mul_assoc]⟩
  · exact ⟨1, by simp, by simpa using heq⟩

theorem nat_deg_eq_lem_18 {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((algebraMap k[X] (RatFunc k) p)⁻¹ * algebraMap k[X] (RatFunc k) q).intDegree =
      (q.natDegree : ℤ) - p.natDegree := by
  rw [RatFunc.intDegree_mul (inv_ne_zero (RatFunc.algebraMap_ne_zero hp)) (RatFunc.algebraMap_ne_zero hq),
    RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  ring

theorem matrix_det_abs_exists_lem_4 {x : RatFunc k} (hx : x ≠ 0) (n : ℕ) : (x ^ n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem matrix_det_exists_lem_26 (A : Matrix (Fin m) (Fin m) k[X]) (hA : A.det ≠ 0) :
    ∃ (P : Matrix (Fin m) (Fin m) k[X]) (Q : Matrix (Fin m) (Fin m) (RatFunc k)) (d : Fin m → ℤ),
      IsUnit P.det ∧ (∀ i j, (Q i j).intDegree ≤ 0) ∧ Q.det ≠ 0 ∧ Q.det.intDegree = 0 ∧
        A.map (algebraMap k[X] (RatFunc k)) =
          P.map (algebraMap k[X] (RatFunc k)) * Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ d l) * Q := by
  obtain ⟨U, hU, h_step_hyp_26672⟩ := matrix_det_nat_deg_eq_lem _ A hA rfl
  set B := U * A with h_step_hyp_21066
  have hB : B.det ≠ 0 := by
    rw [h_step_hyp_21066, Matrix.det_mul]
    exact mul_ne_zero hU.ne_zero hA
  set φ := algebraMap k[X] (RatFunc k) with hφ
  have h_le_hyp_13642 : ∀ n : ℕ, φ (X ^ n) ≠ 0 := fun n => RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  set e : Fin m → RatFunc k := fun i => (φ (X ^ absDef_588 B i))⁻¹ with he
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, e i = (φ (X ^ ∑ i, absDef_588 B i))⁻¹ := by
    rw [he, Finset.prod_inv_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have h_det_ne_zero_hyp_14 : (Matrix.diagonal e * B.map φ).det = (φ (X ^ ∑ i, absDef_588 B i))⁻¹ * φ B.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, mvpoly_poly_tot_deg_le_lem_206, RingHom.map_det]
    rfl
  refine ⟨U⁻¹, Matrix.diagonal e * B.map φ, fun l => (absDef_588 B l : ℤ), Matrix.isUnit_nonsing_inv_det U hU,
    fun i j => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hij : B i j = 0
    · simp [hij]
    · rw [he, nat_deg_eq_lem_18 (pow_ne_zero _ X_ne_zero) hij, natDegree_X_pow]
      have := nat_deg_le_of_matrix_lem B i j
      omega
  · rw [h_det_ne_zero_hyp_14]
    exact mul_ne_zero (inv_ne_zero (h_le_hyp_13642 _)) (RatFunc.algebraMap_ne_zero hB)
  · rw [h_det_ne_zero_hyp_14, nat_deg_eq_lem_18 (pow_ne_zero _ X_ne_zero) hB, natDegree_X_pow, h_step_hyp_26672]
    ring
  · have h_step_hyp_47186 : Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ (absDef_588 B l : ℤ)) * Matrix.diagonal e = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext l
      simp only [he, zpow_natCast, map_pow, hφ, RatFunc.algebraMap_X]
      exact mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (U⁻¹.map φ), h_step_hyp_47186, Matrix.mul_one, ← Matrix.map_mul, h_step_hyp_21066,
      Matrix.nonsing_inv_mul_cancel_left U A hU]

theorem mvpoly_poly_exists_lem_234 (A : Matrix (Fin m) (Fin m) (RatFunc k)) :
    ∃ c : k[X], c ≠ 0 ∧ ∀ i j, ∃ p : k[X],
      algebraMap k[X] (RatFunc k) p = algebraMap k[X] (RatFunc k) c * A i j := by
  refine ⟨∏ i, ∏ j, (A i j).denom, Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _, fun i j => ?_⟩
  obtain ⟨r, hr⟩ : (A i j).denom ∣ ∏ i, ∏ j, (A i j).denom :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).denom) (Finset.mem_univ i))
  refine ⟨(A i j).num * r, ?_⟩
  have h := RatFunc.num_div_denom (A i j)
  rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))] at h
  rw [hr, map_mul, map_mul, h]
  ring

end MatrixLinearNs114

open MatrixLinearNs114 in
theorem matrix_linear_eq_lem_12400 : MatrixLinearNs114 := by
  intro k _ m A hA
  set φ := algebraMap k[X] (RatFunc k) with hφ
  obtain ⟨c, hc, hex⟩ := mvpoly_poly_exists_lem_234 A
  choose A' hA' using hex
  have hφc : φ c ≠ 0 := RatFunc.algebraMap_ne_zero hc
  have mvpoly_poly_coeff_eq_lem_106 : (Matrix.of A').map φ = φ c • A := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hA' i j
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of A').det ≠ 0 := by
    intro h0
    have h := RingHom.map_det φ (Matrix.of A')
    rw [h0, map_zero, RingHom.mapMatrix_apply, mvpoly_poly_coeff_eq_lem_106, Matrix.det_smul] at h
    exact mul_ne_zero (pow_ne_zero _ hφc) hA h.symm
  obtain ⟨P, Q, d, hP, h_step_hyp_9322, h_le_hyp_5894, h_le_hyp_13352, h_le_hyp_14684⟩ := matrix_det_exists_lem_26 (Matrix.of A') diff_det_eq_of_matrix_lem_6
  set u : RatFunc k := (φ c)⁻¹ * φ (X ^ c.natDegree) with hu
  have hu0 : u ≠ 0 := mul_ne_zero (inv_ne_zero hφc) (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero))
  have IsPolyCoeffNatDegLePred6 : u.intDegree = 0 := by
    rw [hu, nat_deg_eq_lem_18 hc (pow_ne_zero _ X_ne_zero), natDegree_X_pow, sub_self]
  refine ⟨P, u • Q, fun l => d l - c.natDegree, hP, fun i j => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    by_cases h : Q i j = 0
    · simp [h]
    · rw [RatFunc.intDegree_mul hu0 h, IsPolyCoeffNatDegLePred6, zero_add]
      exact h_step_hyp_9322 i j
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hu0) h_le_hyp_5894
  · rw [Matrix.det_smul, RatFunc.intDegree_mul (pow_ne_zero _ hu0) h_le_hyp_5894, h_le_hyp_13352, matrix_det_abs_exists_lem_4 hu0, IsPolyCoeffNatDegLePred6]
    simp
  · have hD : Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ (d l - c.natDegree)) * (u • Q) =
        (φ c)⁻¹ • (Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ d l) * Q) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hu, map_pow, hφ, RatFunc.algebraMap_X]
      rw [zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast]
      field_simp
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) hφc) hφc]
      ring
    rw [Matrix.mul_assoc, hD, Matrix.mul_smul, ← Matrix.mul_assoc, ← h_le_hyp_14684, mvpoly_poly_coeff_eq_lem_106, inv_smul_smul₀ hφc]
end Arithmetic2.CoreArithmeticNs3454
