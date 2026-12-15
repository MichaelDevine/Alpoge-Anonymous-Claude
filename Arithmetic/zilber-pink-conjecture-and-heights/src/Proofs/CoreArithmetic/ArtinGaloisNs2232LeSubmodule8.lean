import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.MatrixLinear.MixedShimuraAbsExists138
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearExists

set_option autoImplicit false
namespace MixedShimuraBounds.ArtinGaloisNs2232
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622

theorem val_le_of_submodule_lem_8 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) : IsPolynomialRingsDvdPred4 := fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g)
    (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (polynomial_rings_mem_lem_68 a d core_arithmetic_eq_lem_23704 al g))) fun M M0 ⟨⟨c, h_step_hyp_5426, tac_step_4⟩, core_arithmetic_eq_lem_23704, a0⟩ LinearRecurrenceNs110 r B κ _ θ 𝒯 b => by
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4
  obtain ⟨⟨h_step_hyp_59978, finrankDef_12⟩, -⟩ := a.b.val_fld_2890 g r M c h_step_hyp_5426 tac_step_4
  obtain ⟨𝒟, -⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem a.l.val_fld_3830 coreArithmeticDef_2492 finrankDef_12
  obtain ⟨h_step_hyp_7054, mvpolyPolyDef_182⟩ := (core_arithmetic_eq_lem_23704 r ⊥ 𝒟 LinearRecurrenceNs110 B κ θ 𝒯 b).1
  refine ⟨⟨M0, LinearRecurrenceNs110, ⟨c, h_step_hyp_5426, tac_step_4⟩, 𝒯, b⟩, ⟨h_step_hyp_7054, mvpolyPolyDef_182⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 LinearRecurrenceNs110 B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne z m')
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := mul_ne_zero_iff.1 n
    obtain ⟨convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := coreArithmeticDef_2492.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 polynomial_rings_le_lem_1608) polynomial_rings_not_lem_24, funext fun i =>
      (eq_div_of_mul_eq polynomial_rings_not_lem_24 (congrFun e (i, k.2))).trans (by simp only [artin_galois_exists_lem_240, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 convexMeasureDef_106) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [artin_galois_exists_lem_240, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((coreArithmeticDef_2492.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end MixedShimuraBounds.ArtinGaloisNs2232
