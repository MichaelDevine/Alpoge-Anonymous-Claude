module

public import Proofs.MvPolynomial.MvpolyPolyCard

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

public theorem aux_lem_10411 : auxDef_4543 := by
  intro K _ _ ι μ w v _ aux_sym_6589 aux_sym_446
  have h_step_42221 : subalgebraDef_35 v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (aux_sym_6589 k).1)
  have hAC : subalgebraDef_35 v ≤ (integralClosure (subalgebraDef_35 w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (aux_sym_6589 k).2)
  let toC : subalgebraDef_35 v →+* integralClosure (subalgebraDef_35 w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (subalgebraDef_35 v) (gen w) := (Subalgebra.inclusion h_step_42221).toAlgebra
  haveI : FaithfulSMul (subalgebraDef_35 v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective h_step_42221)
  haveI : IsIntegrallyClosedIn (subalgebraDef_35 v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective h_step_42221, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (subalgebraDef_35 w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (subalgebraDef_35 w) (x : K) :=
      isIntegral_trans (A := integralClosure (subalgebraDef_35 w) K) _ hxC
    exact ⟨⟨x, aux_sym_446 x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (subalgebraDef_35 v) (gen w)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268
