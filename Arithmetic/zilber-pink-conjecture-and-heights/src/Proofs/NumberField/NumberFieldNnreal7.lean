import Proofs.NumberField.NumberFieldLogEnnreal6
import Proofs.General.NnrealEq3

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.E.AuxNs124

theorem aux_lem_22075 (aux_sym_8904 : AuxNs2030.AuxNs2078) : nnrealDef_21 := by
  intro A q w Θ R N m aux_sym_7538 h_step_14431 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.aux_sym_68 q).aux_sym_10069 ((A.aux_sym_68 q).aux_sym_344 (m • w)) = 0 := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem (m • w) (m • w)).2.1
  have aux_sym_4542 : AuxNs3783 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := aux_iff_lem_984.2 (by simpa using hw.smul N)
  have mΘ : AuxNs3783 Θ 1 ((N * R : ℕ) : ℝ) :=
    (aux_iff_lem_984.2 hΘ).aux_lem_11740 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := aux_sym_8904 A one_pos (aux_sym_7538.smul _) h_step_14431 aux_sym_4542 mΘ q _ hvol
  have h1 := ((A.aux_sym_68 q).dist_eq_zero_lem_4 ((N : ℝ≥0) • w) (m • w)).1
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_3973, aux_sym_2604] at h1
  have h2 := (abs_le.1 ((A.aux_sym_68 q).dist_le_lem_175 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.aux_sym_68 q).aux_sym_344 (m • w)))).2
  rw [(A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871] at h2
  have h3 := (A.aux_sym_68 q).aux_sym_1544 m 0 Θ ((A.aux_sym_68 q).aux_sym_344 (m • w))
  rw [aux_sym_6440.aux_eq_lem_6083] at h3
  have hsq := aux_eq_lem_15214 ((N : ℝ≥0) • w.aux_sym_2728) Θ.aux_sym_2728
  rw [← aux_sym_6440.eq_of_nnreal_lem_268, aux_lem_4296, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, aux_sym_1725] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have h_step_15979 := aux_le_lem_3126 (W := aux_sym_2804 w.aux_sym_2728) (B := aux_sym_2804 ((N : ℝ≥0) • w ⊞₂ Θ).aux_sym_2728) (I := aux_sym_6129 w.aux_sym_2728 Θ.aux_sym_2728)
    (T := aux_sym_2804 Θ.aux_sym_2728) hN' hsq
  unfold AuxNs4244.aux_sym_3621
  rw [h3, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_3973]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.aux_sym_68 q).b Θ ((A.aux_sym_68 q).aux_sym_344 (m • w)) ≤ A.B.aux_sym_139 q ((N : ℝ≥0) • w) Θ
      + m * aux_sym_2804 w.aux_sym_2728 * aux_sym_2804 ((N : ℝ≥0) • w ⊞₂ Θ).aux_sym_2728 - N * m * aux_sym_2804 w.aux_sym_2728 ^ 2 := by
    nlinarith
  have aux_sym_3668 := mul_le_mul_of_nonneg_left h_step_15979 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N)) = m * m * (aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263
