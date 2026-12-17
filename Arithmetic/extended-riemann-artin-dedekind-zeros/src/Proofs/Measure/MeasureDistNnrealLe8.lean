module
public import Proofs.Measure.MeasureZmodFilter25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureDistNs8
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem dist_le_lem_260 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {x x' : w.A.M.F} {o : ℝ} (hx : w.aux_sym_49 x sc.G sc.G o)
    (hx' : w.aux_sym_49 x' sc.G sc.G o) :
    sc.ω.AuxNs6603 (1 / sc.T) fun P =>
      dist (w.A.auxDef_6224 P (x ⊞₂ x')) (w.A.auxDef_6224 P x ⊞₂ w.A.auxDef_6224 P x') ≤ 4 * o + 1 / sc.T := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_41509 : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
  set S : ℝ := sc.G + 1 with h_step_38171
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [h_step_38171]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_step_50292⟩ := w.dist_le_lem_28 hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with h_step_23840
  have hK : 0 < K := by positivity
  have h_step_29987 : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have h_step_6298 : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left h_step_41509.le sc.aux_sym_1729 sc.aux_sym_2272
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.fld_1990
    have hS2 : S ≤ 2 * sc.G := by rw [h_step_38171]; linarith
    have h_step_42082 : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have aux_sym_7114 : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul h_step_42082 h_step_41943 aux_sym_4786.le (by positivity)
      nlinarith
    have aux_sym_9278 : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 aux_sym_9278 (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have h_step_45095 : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have h_step_44386 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have aux_sym_7004 : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) h_step_44386
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [h_step_6298, div_le_div_iff₀ (mul_pos hK sc.ω.fld_258) aux_sym_4786, one_mul, h_step_23840, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have aux_sym_7858 : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [aux_sym_7858]; linarith
  refine AuxNs26.AuxNs6603.mono sc.ω (h_step_50292 sc.ω K hK) h_step_29987 ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [h_step_23840]; field_simp; ring
  rw [hsq] at h1
  have h_step_48525 : dist (w.A.auxDef_6224 P (y ⊞₂ z)) (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.dist_le_lem_162 P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := aux_sym_10020.dist_lem_19 x x' y z
  have a3 := aux_sym_10020.dist_lem_19 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x')
  have aux_sym_6438 := w.dist_le_lem_162 P y x
  have aux_sym_6135 := w.dist_le_lem_162 P z x'
  have t := dist_triangle4 (w.A.auxDef_6224 P (x ⊞₂ x')) (w.A.auxDef_6224 P (y ⊞₂ z))
    (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) (w.A.auxDef_6224 P x ⊞₂ w.A.auxDef_6224 P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end aux_sym_10207.aux_sym_142.MeasureDistNs8
