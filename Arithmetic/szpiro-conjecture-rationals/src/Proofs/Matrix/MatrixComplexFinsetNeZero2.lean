module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs579

theorem complex_ne_zero_lem_40 (σ : SL(2, ℤ)) (τ : ℍ) :
    ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have aux_sym_6739 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_im,
    coe_re, zero_mul, add_zero] at aux_sym_6739
  have hc : σ 1 0 = 0 := by
    have := mul_eq_zero.mp aux_sym_6739
    rcases this with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_pos.ne'
  have hd : σ 1 1 = 0 := by
    rw [hc] at h
    simpa using h
  have aux_sym_6395 := Matrix.SpecialLinearGroup.det_coe σ
  rw [Matrix.det_fin_two, hc, hd] at aux_sym_6395
  simp at aux_sym_6395

end AuxNs579

open AuxNs579 in
theorem aux_lem_25274 : AuxNs579 := by
  intro w m k γ P hP hinj hrel
  have hN : (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}).Countable :=
    Set.countable_iUnion fun j => hrel.preimage (MulAction.injective (γ j))
  have hsub : {τ : ℍ | Function.Injective fun i => w (γ i • τ)} \
      (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}) ⊆
      {τ : ℍ | ∀ i, P i τ = 0} := by
    rintro τ ⟨h_step_18860, h_step_42157⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at h_step_42157
    have aux_sym_6589 : (fun i => P i τ) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero h_step_18860 fun j => ?_
      have h0 := h_step_42157 j
      simp only [hP _ (γ j) τ, mul_assoc, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (complex_ne_zero_lem_40 _ _))
    exact fun i => congrFun aux_sym_6589 i
  intro aux_sym_5944
  exact hinj (((aux_sym_5944.mono hsub).union hN).mono (Set.subset_sdiff_union _ _))

end AuxNs3019
