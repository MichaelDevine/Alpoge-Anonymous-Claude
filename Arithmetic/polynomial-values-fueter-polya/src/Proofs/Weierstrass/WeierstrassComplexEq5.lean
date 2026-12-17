module
public import Proofs.Weierstrass.WeierstrassComplex

@[expose] public section

namespace AuxNs3019

theorem eq_of_weierstrass_complex_lem_12 (hF : weierstrassComplexDef_18) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : weierstrassComplexDef_10 W₁ L₁) (hL₂ : weierstrassComplexDef_10 W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (a * z) := by
  classical
  have hs := aux_surjective_lem_66 hF hL₁
  have key : ∀ z w, aux_sym_8733 W₁ L₁ z = aux_sym_8733 W₁ L₁ w →
      aux_sym_8733 W₂ L₂ (a * z) = aux_sym_8733 W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← iff_of_complex_lem_109 hF hL₁]
      have e := eq_of_complex_lem_104 hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (iff_of_complex_lem_109 hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := eq_of_complex_lem_104 hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, aux_sym_8733 W₂ L₂ (a * Function.surjInv hs (aux_sym_8733 W₁ L₁ z)) =
      aux_sym_8733 W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ aux_sym_8733 W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(iff_of_complex_lem_109 hF hL₁ 0).2 (zero_mem _), mul_zero,
      (iff_of_complex_lem_109 hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← eq_of_complex_lem_104 hF hL₁, hΨ, hΨ, hΨ, mul_add, eq_of_complex_lem_104 hF hL₂]

end AuxNs3019
