import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists4

set_option autoImplicit false
namespace AuxNs5875.aux_sym_7689
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218

theorem aux_lem_16925 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) : complexDef_656 := fun g => aux_sym_2832.AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 g)
    (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_10135 g) (aux_sym_1285 a d aux_sym_10135 al g))) fun M M0 ⟨⟨c, h_step_4764, aux_sym_1573⟩, aux_sym_10135, a0⟩ aux_sym_7414 r B κ _ θ 𝒯 b => by
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c h_step_4764 aux_sym_1573
  obtain ⟨⟨h_step_53088, aux_sym_5355⟩, -⟩ := a.b.aux_sym_4840 g r M c h_step_4764 aux_sym_1573
  obtain ⟨𝒟, -⟩ := AuxNs893.aux_sym_220.aux_lem_26175 a.l.fld_1691 aux_sym_9404 aux_sym_5355
  obtain ⟨h_step_6179, aux_sym_1403⟩ := (aux_sym_10135 r ⊥ 𝒟 aux_sym_7414 B κ θ 𝒯 b).1
  refine ⟨⟨M0, aux_sym_7414, ⟨c, h_step_4764, aux_sym_1573⟩, 𝒯, b⟩, ⟨h_step_6179, aux_sym_1403⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 aux_sym_7414 B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (aux_sym_1403.ne z m')
    obtain ⟨n1, aux_sym_6544⟩ := mul_ne_zero_iff.1 n
    obtain ⟨aux_sym_1186, aux_sym_9071⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := aux_sym_9404.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 aux_sym_9071) aux_sym_6544, funext fun i =>
      (eq_div_of_mul_eq aux_sym_6544 (congrFun e (i, k.2))).trans (by simp only [aux_sym_2838, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 aux_sym_1186) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [aux_sym_2838, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((aux_sym_9404.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end AuxNs5875.aux_sym_7689
