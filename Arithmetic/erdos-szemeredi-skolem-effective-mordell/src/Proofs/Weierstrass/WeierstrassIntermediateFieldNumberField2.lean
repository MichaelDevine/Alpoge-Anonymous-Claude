import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual

open AlgebraicGeometry NumberField AuxNs4886 AuxNs1944 AuxNs372 aux_sym_1701

namespace AuxNs3745

def auxDef_10860 : aux_sym_4014 := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : aux_sym_4014) (by norm_num : 0 < 3))

theorem aux_eq_lem_3445 : auxDef_10860 ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : aux_sym_4014) (by norm_num : 0 < 3))

abbrev intermediateFieldDef_51 : AuxStruct297 := IntermediateField.adjoin ℚ {auxDef_10860}

instance : NumberField intermediateFieldDef_51 where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic auxDef_10860).isIntegral

def aux_sym_147 : intermediateFieldDef_51 := ⟨auxDef_10860, IntermediateField.mem_adjoin_simple_self ℚ auxDef_10860⟩

theorem aux_eq_lem_6172 : aux_sym_147 ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact aux_eq_lem_3445.trans (map_ofNat (algebraMap intermediateFieldDef_51 aux_sym_4014) 28).symm

def auxDef_12515 : 𝓞 intermediateFieldDef_51 :=
  ⟨aux_sym_147, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [aux_eq_lem_6172]
    have h_step_45654 := (28 : 𝓞 intermediateFieldDef_51).isIntegral_coe
    rwa [map_ofNat] at h_step_45654⟩

theorem aux_eq_lem_14463 : auxDef_12515 ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact aux_eq_lem_6172

def weierstrassDef_62 : WeierstrassCurve.Projective (𝓞 intermediateFieldDef_51) := ⟨auxDef_12515, 0, 1, 0, 0⟩

theorem aux_eq_lem_7044 : weierstrassDef_62.Δ = 1 := by
  have h := aux_eq_lem_14463
  simp only [weierstrassDef_62, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def weierstrassAlgHomDef_2 : WeierstrassCurve.Projective intermediateFieldDef_51 :=
  weierstrassDef_62.map (algebraMap (𝓞 intermediateFieldDef_51) intermediateFieldDef_51)

instance : weierstrassAlgHomDef_2.IsElliptic :=
  ⟨by rw [weierstrassAlgHomDef_2, WeierstrassCurve.map_Δ, aux_eq_lem_7044, map_one]; exact isUnit_one⟩

end AuxNs3745

open AuxNs3745 in
theorem aux_lem_24167 : AuxNs3745 := by
  intro hUp h_step_33728 h_step_4500 h_step_7204 h_step_36944 h_step_35302 h_step_47929 g
  obtain ⟨E, c, hdim, hc⟩ := h_step_36944 h_step_4500 h_step_7204 intermediateFieldDef_51 weierstrassAlgHomDef_2
  have hE : auxDef_7796 (⟨E.X, E.grp, E.proper, E.integral⟩ : AuxNs6036 intermediateFieldDef_51) :=
    h_step_47929 h_step_35302 intermediateFieldDef_51 weierstrassDef_62 E c (by rw [aux_eq_lem_7044]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : AuxNs6036 intermediateFieldDef_51, B.dim = n ∧ auxDef_7796 B := by
    induction n with
    | zero => exact (h_step_33728 intermediateFieldDef_51).1
    | succ n ih =>
      obtain ⟨B, hB, aux_sym_6184⟩ := ih
      obtain ⟨C, hC, aux_sym_10051⟩ := (h_step_33728 intermediateFieldDef_51).2 B _ aux_sym_6184 hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), aux_sym_10051⟩
  obtain ⟨A, hA, h_step_5902⟩ := key g
  refine ⟨intermediateFieldDef_51, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, h_step_34408⟩ := hUp intermediateFieldDef_51 L a A h_step_5902
  exact ⟨A', ψ, 𝒩, hψ, h_step_34408⟩

end aux_sym_5167.aux_sym_6953.Dual
