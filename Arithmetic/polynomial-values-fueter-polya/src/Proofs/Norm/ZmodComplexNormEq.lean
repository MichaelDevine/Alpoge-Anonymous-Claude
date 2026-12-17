module
public import Proofs.Matrix.MatrixZmodPrime16

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Complex Real

namespace AuxNs4595

private lemma complex_eq_lem_157 {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((x : ℂ) * z) ^ w = (x : ℂ) ^ w * z ^ w := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx' hz), log_ofReal_mul hx hz, ofReal_log hx.le, add_mul,
    Complex.exp_add, ← cpow_def_of_ne_zero hx', ← cpow_def_of_ne_zero hz]

private lemma complex_sqrt_eq_lem_3 (M : ℕ) [NeZero M] {τ : ℂ} (hτ : τ ≠ 0) :
    (-I * τ) ^ (1 / 2 : ℂ) = (Real.sqrt M : ℂ) * (-I * (τ / M)) ^ (1 / 2 : ℂ) := by
  have h_step_52482 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hz : -I * (τ / M) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hτ hM)
  have hsplit : -I * τ = ((M : ℝ) : ℂ) * (-I * (τ / M)) := by
    push_cast
    field_simp
  rw [hsplit, complex_eq_lem_157 h_step_52482 hz, Real.sqrt_eq_rpow, ofReal_cpow h_step_52482.le]
  push_cast
  rfl

private lemma zmod_complex_lem_11 (M : ℕ) [NeZero M] (r : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ t : ZMod M, ZMod.stdAddChar (r * t) * zmodComplexExpDef_2 M t τ =
      jacobiTheta₂ ((r.val : ℂ) / M) (τ / M) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h_step_34731 : 0 < (τ / M).im := by
    rw [div_natCast_im]
    exact div_pos hτ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  have hs : Summable (fun m : ℤ => cexp (π * I * τ * m ^ 2 / M)) := by
    refine ((summable_jacobiTheta₂_term_iff 0 (τ / M)).mpr h_step_34731).congr fun m => ?_
    rw [jacobiTheta₂_term]
    congr 1
    ring
  have aux_sym_9897 : ∀ t : ZMod M, Summable (fun m : ℤ =>
      if (m : ZMod M) = t then cexp (π * I * τ * m ^ 2 / M) else 0) := fun t =>
    hs.norm.of_norm_bounded fun m => by split_ifs <;> simp
  unfold zmodComplexExpDef_2
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun t _ => (aux_sym_9897 t).mul_left _, jacobiTheta₂]
  refine tsum_congr fun m => ?_
  simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcast : r * (m : ZMod M) = (((r.val : ℤ) * m : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma complex_eq_of_zmod_lem_3 (M : ℕ) [NeZero M] (r : ZMod M) {τ : ℂ} (hτ : τ ≠ 0) :
    zmodComplexExpDef_2 M r (-1 / τ) = cexp (-π * I * (r.val : ℂ) ^ 2 / (M * τ)) *
      jacobiTheta₂ (-(r.val : ℂ) / τ) (-M / τ) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h_step_12873 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
  set g : ℤ → ℤ := fun j => (r.val : ℤ) + M * j with hg
  have hinj : Function.Injective g := fun a b hab => by
    simp only [hg, add_right_inj] at hab
    exact mul_left_cancel₀ h_step_12873 hab
  have hsupp : Function.support (fun m : ℤ =>
      if (m : ZMod M) = r then cexp (π * I * (-1 / τ) * m ^ 2 / M) else 0) ⊆ Set.range g := by
    intro m hm
    have h_step_37784 : (m : ZMod M) = r := by
      by_contra h
      exact hm (by simp [h])
    have hdvd : (M : ℤ) ∣ m - r.val := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa [ZMod.natCast_val] using h_step_37784.symm
    obtain ⟨j, hj⟩ := hdvd
    exact ⟨j, by simp only [hg]; linarith⟩
  unfold zmodComplexExpDef_2
  rw [← hinj.tsum_eq hsupp, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have h_step_9107 : ((g j : ℤ) : ZMod M) = r := by simp [hg]
  simp only [h_step_9107, ite_true]
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp only [hg]
  push_cast
  field_simp
  ring

end AuxNs4595

open AuxNs4595 in
theorem aux_lem_1856 : AuxNs4595 := by
  intro M _ r τ hτ
  have h_step_31128 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h_step_54948 : (Real.sqrt M : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))))
  have aux_sym_5406 : (-I * (τ / M)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero h_step_31128 hM) h.1
  rw [zmod_complex_lem_11 M r hτ, complex_eq_of_zmod_lem_3 M r h_step_31128,
    jacobiTheta₂_functional_equation ((r.val : ℂ) / M) (τ / M), complex_sqrt_eq_lem_3 M h_step_31128,
    show ((r.val : ℂ) / M) / (τ / M) = (r.val : ℂ) / τ by field_simp,
    show (-1 : ℂ) / (τ / M) = -M / τ by field_simp,
    show -(π : ℂ) * I * ((r.val : ℂ) / M) ^ 2 / (τ / M) = -π * I * (r.val : ℂ) ^ 2 / (M * τ) by
      field_simp,
    neg_div, jacobiTheta₂_neg_left]
  generalize (-I * (τ / M)) ^ (1 / 2 : ℂ) = s at aux_sym_5406 ⊢
  field_simp

end aux_sym_5167.AuxNs105.aux_sym_66
