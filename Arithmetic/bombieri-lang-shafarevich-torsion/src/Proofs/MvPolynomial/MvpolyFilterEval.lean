import Proofs.MvPolynomial.MvpolyPolyLinearMap
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleNeZero2
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs6745
open MvPolynomial Filter aux_sym_10601.A

theorem aux_sym_1460 (aux_sym_9338 : aux_sym_3208) (dom : AuxNs3028) (aux_sym_10069 : auxDef_4962) : aux_sym_4970.idealComplexEventuallyDef_2 := by
  intro ι _ p Z h zp aux_sym_5944
  obtain ⟨r, π, v, l, i⟩ := aux_decl_210 h
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_lem_5538 aux_sym_9338 dom h i aux_sym_5944
  obtain ⟨a, e, h1, h2⟩ := aux_decl_923 aux_sym_10069 v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087
  refine ⟨r, aux_sym_8407, a, aux_sym_6691, ⟨π, B, l, aux_sym_9577, aux_sym_9087, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, aux_sym_9486, q⟩ := h1 π' l'
    exact ⟨C, C0, aux_sym_9486, fun x o => (aux_sym_7754 π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, aux_sym_9486, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, aux_sym_9486.trans aux_sym_5404, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, aux_sym_7754] at this

end aux_sym_4970.AuxNs6745
