module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

@[expose] public section

namespace AuxNs3019

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma aux_eq_lem_7104
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma aux_eq_lem_11495
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := aux_eq_lem_7104 H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  change (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma sum_eq_lem_741 (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma complex_le_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ auxDef_564 (W.map (Int.castRingHom ℂ)) := by
  unfold auxDef_564
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have aux_sym_10106 : W.c₆ ≠ 0 := by
      intro aux_sym_10106
      apply hΔ
      have := W.c_relation
      rw [h4, aux_sym_10106] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs aux_sym_10106
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma aux_lt_lem_1138 (A B : ℤ) : 0 < logDef_64 A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma sum_of_lin_indep_lem {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (aux_sym_6589 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply aux_sym_6589
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem aux_lem_33171 : auxDef_2276 := by
  intro d s hSM h_step_20385 h_step_35765 h_step_47775 k W hΔ aux_sym_2099 P hP
  obtain ⟨hd, hL⟩ := h_step_35765
  have aux_sym_6653 : (0 : ℝ) < d := one_div_pos.1 hd
  obtain ⟨A, B, e, hdisc, h_step_23599, hsize, h_step_43670⟩ := hSM W hΔ aux_sym_2099
  have hH : ∀ x y, filterDef_7 (e (x + y)) + filterDef_7 (e (x - y)) =
      2 * filterDef_7 (e x) + 2 * filterDef_7 (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact h_step_20385 A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := aux_eq_lem_11495 (fun x => filterDef_7 (e x)) hH
  let aux_sym_1872 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : aux_decl_123 (W.baseChange ℚ) P = aux_sym_1872.det := by
    unfold aux_decl_123
    congr 1
    ext i j
    simp only [Matrix.of_apply, aux_sym_1872, hF, h_step_43670]
  have hsymm : aux_sym_1872.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, aux_sym_1872, hF, add_comm (P j) (P i)]
    ring
  set μ := 1 / (d : ℝ) * logDef_64 A B with h_step_44800
  have hμ : 0 < μ := mul_pos hd (aux_lt_lem_1138 A B)
  have aux_sym_8976 : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, aux_sym_1872 i j * v i * v j := by
    intro v aux_sym_6589
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact sum_of_lin_indep_lem hP aux_sym_6589
    have h1 := hL A B hdisc h_step_23599 _ hnt
    rw [← hdiag, sum_eq_lem_741] at h1
    exact h1
  obtain ⟨U, hU⟩ := h_step_47775 k aux_sym_1872 μ hsymm hμ aux_sym_8976
  have aux_sym_10077 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have aux_sym_8200 : μ ^ k ≤ ∏ l, ∑ i, ∑ j, aux_sym_1872 i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => aux_sym_8976 _ (aux_sym_10077 l))
    simpa using this
  set m := k * (k - 1) / 2
  have aux_sym_6395 : μ ^ k ≤ (4 / 3) ^ m * aux_sym_1872.det := aux_sym_8200.trans hU
  have h_step_5008 : 0 ≤ aux_sym_1872.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ m * aux_sym_1872.det := (pow_pos hμ k).trans_le aux_sym_6395
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have aux_sym_5417 : 0 ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) :=
    Real.log_nonneg (complex_le_of_weierstrass_lem_2 W hΔ)
  have hsμ : log (auxDef_564 (W.map (Int.castRingHom ℂ))) ≤ (d : ℝ) * s * μ := by
    rw [h_step_44800, ← mul_assoc, mul_assoc (d : ℝ), mul_comm (s : ℝ), ← mul_assoc,
      mul_one_div_cancel aux_sym_6653.ne', one_mul]
    exact hsize
  have aux_sym_5406 : log (auxDef_564 (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ aux_sym_5417 hsμ k
  have h_step_53731 : (4 / 3 : ℝ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [hreg]
  unfold auxDef_4434
  push_cast
  calc log (auxDef_564 (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := aux_sym_5406
    _ ≤ ((d : ℝ) * s) ^ k * ((4 / 3) ^ m * aux_sym_1872.det) :=
        mul_le_mul_of_nonneg_left aux_sym_6395 (by positivity)
    _ ≤ ((d : ℝ) * s) ^ k * (2 ^ m * aux_sym_1872.det) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_53731 h_step_5008) (by positivity)
    _ = 2 ^ m * ((d : ℝ) * s) ^ k * aux_sym_1872.det := by ring

end AuxNs3019
