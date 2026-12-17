import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.MvPolynomial.MvpolyComplexEval

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384

theorem aux_lem_32833 : AuxStruct91 → complexDef_353 := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.toAuxStruct41
  have s := aux_sym_10335.aux_decl_21 K o.fld_889 o.fld_251 o.fld_1182 (aux_sym_7006 K (aux_lem_11114 K hs (aux_sym_2745 1))) hN (aux_lem_11114 K hn (aux_sym_2745 1)) hk hT hp hG hy hτ
  refine aux_decl_314 s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, x, t, i, v1, v2, v3, aux_sym_5719⟩ =>
    ⟨a none, fun o => a (some o), f, u1, aux_sym_8753, aux_sym_10939 none, fun o => aux_sym_10939 (some o), u4, fun x t h => (h_step_45198 x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, aux_sym_5719⟩,
    fun ⟨a₀, a, f, u1, aux_sym_8753, u0, aux_sym_10939, u4, h_step_45198, x, t, v, i, aux_sym_5719⟩ => ⟨fun o => o.elim a₀ a, f, u1, aux_sym_8753, Option.forall.2 ⟨u0, aux_sym_10939⟩, u4,
      fun x t h1 h2 h3 => (h_step_45198 x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, aux_sym_5719⟩⟩)

end aux_sym_7646.C
