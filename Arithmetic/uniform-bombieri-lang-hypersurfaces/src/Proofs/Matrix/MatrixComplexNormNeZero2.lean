module

public import Proofs.Complex.ComplexLe2
public import Proofs.Complex.ComplexFinsetIff

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem complex_norm_ne_zero_lem_6 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ aux_sym_6642 m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      iSupDef_5 (aux_sym_5569 x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := aux_eq_lem_7359 (aux_sym_5569 x τ)
  obtain ⟨aux_sym_5150, hm, -⟩ := aux_iff_lem_551.mp hx
  have aux_sym_6653 : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← aux_sym_5150, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast aux_sym_6653
  have hτ' := complex_eq_lem_47 hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (aux_sym_5569 x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have aux_sym_6739 : (aux_sym_5569 x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have aux_sym_6395 := γ.det_coe
    rw [Matrix.det_fin_two] at aux_sym_6395
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at aux_sym_6395
    simp at aux_sym_6395
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (aux_sym_5569 x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (aux_sym_5569 x τ) = denom γ (aux_sym_5569 x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, aux_sym_6739, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← aux_sym_5150]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast aux_sym_6653
    push_cast
    field_simp
    rfl

end aux_sym_3002
