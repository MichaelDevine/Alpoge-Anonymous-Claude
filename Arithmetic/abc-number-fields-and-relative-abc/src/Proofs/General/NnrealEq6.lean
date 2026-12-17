import Proofs.General.EnnrealNnreal3
import Proofs.Measure.MeasurePolyFilter
import Proofs.Measure.MeasureIntegrableIntegral45

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem aux_lem_4296 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

theorem aux_le_lem_3126 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem aux_lem_28137 : AuxNs222 := by
  intro A d q w Θ R N m aux_sym_7538 h_step_14431 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).aux_sym_10069 ((A.pl q).aux_sym_344 (m • w)) = 0 := ((A.pl q).dist_nnreal_eq_zero_lem (m • w) (m • w)).2.1
  have aux_sym_4542 : AuxNs3783 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := aux_iff_lem_984.2 (by simpa using hw.smul N)
  have mΘ : AuxNs3783 Θ 1 ((N * R : ℕ) : ℝ) :=
    (aux_iff_lem_984.2 hΘ).aux_lem_11740 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.aux_le_lem_4988 one_pos (aux_sym_7538.smul _) h_step_14431 aux_sym_4542 mΘ q _ hvol
  have h1 := ((A.pl q).dist_eq_zero_lem_4 ((N : ℝ≥0) • w) (m • w)).1
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_3973, aux_sym_2604] at h1
  have h2 := (abs_le.1 ((A.pl q).dist_le_lem_175 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).aux_sym_344 (m • w)))).2
  rw [(A.pl q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871] at h2
  have h3 := (A.pl q).aux_sym_1544 m 0 Θ ((A.pl q).aux_sym_344 (m • w))
  rw [aux_sym_6440.aux_eq_lem_6083] at h3
  have hsq := aux_eq_lem_15214 ((N : ℝ≥0) • w.aux_sym_2728) Θ.aux_sym_2728
  rw [← aux_sym_6440.eq_of_nnreal_lem_268, aux_lem_4296, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, aux_sym_1725] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have h_step_15979 := aux_le_lem_3126 (W := aux_sym_2804 w.aux_sym_2728) (B := aux_sym_2804 ((N : ℝ≥0) • w ⊞₂ Θ).aux_sym_2728)
      (I := aux_sym_6129 w.aux_sym_2728 Θ.aux_sym_2728)
    (T := aux_sym_2804 Θ.aux_sym_2728) hN' hsq
  unfold aux_decl_368
  rw [h3, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_3973]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).aux_sym_344 (m • w)) ≤ A.aux_sym_139 q ((N : ℝ≥0) • w) Θ
      + m * aux_sym_2804 w.aux_sym_2728 * aux_sym_2804 ((N : ℝ≥0) • w ⊞₂ Θ).aux_sym_2728 - N * m * aux_sym_2804 w.aux_sym_2728 ^ 2 := by
    nlinarith
  have aux_sym_3668 := mul_le_mul_of_nonneg_left h_step_15979 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N)) = m * m * (aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end aux_sym_5167.E.AuxNs124
