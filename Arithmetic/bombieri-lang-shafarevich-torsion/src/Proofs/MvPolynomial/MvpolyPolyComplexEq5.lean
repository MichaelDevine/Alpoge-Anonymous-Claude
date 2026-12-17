import Proofs.General.AuxLemmas407
import Proofs.MvPolynomial.MvpolyPolyComplexLe
import Proofs.Polynomial.PolyComplexNormLe2

noncomputable section

open Polynomial

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.MvpolyPolyNs87

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.AuxNs4516
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs5818.MvpolyPolyNs78

variable {n : ℕ} (Z : aux_sym_280 n)

private theorem aux_eq_lem_16572 (ξ : AuxStruct22 n) (t : ℂ) :
    aux_sym_636 Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem mvpoly_poly_lem_11 (ξ : AuxStruct22 n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem mvpoly_poly_eq_lem_24 (ξ : AuxStruct22 n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem mvpoly_eval_iff_of_complex_lem (ξ : AuxStruct22 n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ aux_sym_636 Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (mvpoly_poly_lem_11 Z ξ).ne_zero, IsRoot.def, aux_eq_lem_16572]

theorem complex_norm_eq_zero_lem_4 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : AuxStruct22 n) (t : ℂ),
    aux_sym_636 Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => mvpoly_complex_le_lem_14 (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := norm_sum_le_of_complex_lem_26 (mvpoly_poly_lem_11 Z ξ) ((mvpoly_eval_iff_of_complex_lem Z ξ t).2 ht |> fun h =>
    (mem_roots (mvpoly_poly_lem_11 Z ξ).ne_zero).1 h)
  rw [mvpoly_poly_eq_lem_24 Z ξ] at h1
  have h_step_10907 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem mvpoly_complex_ne_zero_lem_4 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : AuxStruct22 n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0 → aux_sym_636 Z.eqn (ξ, t) = 0 → aux_sym_636 Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨aux_sym_10459, Lr, hKr, aux_sym_5102⟩ := complex_norm_eq_zero_lem_4 Z
  obtain ⟨a, b, hab⟩ := Z.aux_sym_1393
  obtain ⟨Cb, aux_sym_1352, hb⟩ := norm_eval_le_of_complex_lem_2 b
  refine ⟨(|Cb| + 1) * (1 + aux_sym_10459) ^ aux_sym_1352 * (2 * aux_sym_10459) ^ (Z.eqn.natDegree - 2),
    aux_sym_1352 + Lr * aux_sym_1352 + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' aux_sym_8036 => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h_step_24291 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ aux_sym_10459 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => aux_sym_5102 ξ u ((mvpoly_eval_iff_of_complex_lem Z ξ u).1 hu)
  have aux_sym_2511 := poly_norm_le_of_complex_lem_6 (mvpoly_poly_lem_11 Z ξ) hR ((mvpoly_eval_iff_of_complex_lem Z ξ t).2 ht)
    ((mvpoly_eval_iff_of_complex_lem Z ξ t').2 ht') aux_sym_8036
  rw [mvpoly_poly_eq_lem_24 Z ξ] at aux_sym_2511
  have h_step_20222 : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.aux_sym_8326 := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← aux_eq_lem_16572]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + aux_sym_10459) * (1 + ‖ξ‖) ^ Lr := by
    have := aux_sym_5102 ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ aux_sym_1352 * ((1 + aux_sym_10459) * (1 + ‖ξ‖) ^ Lr) ^ aux_sym_1352 := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t aux_sym_1352) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.aux_sym_8326‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← h_step_20222, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ aux_sym_1352 * ((1 + aux_sym_10459) * (1 + ‖ξ‖) ^ Lr) ^ aux_sym_1352) *
          (‖t - t'‖ * (2 * (aux_sym_10459 * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt aux_sym_2511 (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + aux_sym_10459) ^ aux_sym_1352 * (2 * aux_sym_10459) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (aux_sym_1352 + Lr * aux_sym_1352 + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + aux_sym_10459) ^ aux_sym_1352 * (2 * aux_sym_10459) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (aux_sym_1352 + Lr * aux_sym_1352 + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem complex_norm_eq_zero_lem_3 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : AuxStruct22 n) (t s : ℂ),
    aux_sym_636 Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖aux_sym_636 Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨aux_sym_10459, Lr, hKr, aux_sym_5102⟩ := complex_norm_eq_zero_lem_4 Z
  refine ⟨(2 * aux_sym_10459 + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h_step_24291 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ aux_sym_10459 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => aux_sym_5102 ξ u ((mvpoly_eval_iff_of_complex_lem Z ξ u).1 hu)
  have h := poly_norm_le_of_complex_lem_15 (mvpoly_poly_lem_11 Z ξ) hR ((mvpoly_eval_iff_of_complex_lem Z ξ t).2 ht) s
  rw [mvpoly_poly_eq_lem_24 Z ξ, ← aux_eq_lem_16572] at h
  have hs : ‖s‖ + aux_sym_10459 * (1 + ‖ξ‖) ^ Lr ≤ (2 * aux_sym_10459 + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := aux_sym_5102 ξ t ht
    nlinarith
  calc ‖aux_sym_636 Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + aux_sym_10459 * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * aux_sym_10459 + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * aux_sym_10459 + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem norm_eq_zero_of_poly_complex_lem (ξ : AuxStruct22 n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖aux_sym_636 Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, aux_sym_636 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [aux_eq_lem_16572, ← mvpoly_poly_eq_lem_24 Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := norm_lt_of_poly_complex_lem_3 (mvpoly_poly_lem_11 Z ξ) hρ hs
  exact ⟨t, (mvpoly_eval_iff_of_complex_lem Z ξ t).1 ht, hst⟩

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.MvpolyPolyNs87
