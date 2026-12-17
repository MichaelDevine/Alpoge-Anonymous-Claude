import Proofs.MvPolynomial.MvpolyPolyMatrix170
import Proofs.MvPolynomial.MvpolyMatrixLinIndep6
import Proofs.Polynomial.PolyMatrixComplex6
import Proofs.MvPolynomial.MvpolyMatrixTrace14

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_7303
open aux_sym_10278 aux_sym_6529
theorem aux_lem_30442 (lv : aux_sym_9078.auxDef_1590) (a2 : aux_sym_9078.aux_sym_10) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_10256 : F.aux_sym_3740) (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (mu : auxDef_3514) (up : auxDef_9595) (aux_sym_8874 : auxDef_9806)
    (aux_sym_4919 : U.mvpolyComplexEvalDef_40) (aux_sym_9439 : auxDef_10271) (aux_sym_3011 : auxDef_8152) (s1 : auxDef_1968) (aux_sym_4091 : auxDef_2806) (aux_sym_6407 : AuxNs5161.auxDef_13518) (aux_sym_8265 : aux_sym_6529.auxDef_9209) (fg : auxDef_7921) (aux_sym_5739 : auxDef_8314) (aux_sym_4477 : auxDef_12837)
    (aux_sym_4363 : sumDef_34) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (aux_sym_10290 : auxDef_9238) (aux_sym_1543 : auxDef_3082) (aux_sym_8848 : detNormDef_4) (aux_sym_5344 : aux_sym_7303.auxDef_502) (aux_sym_8693 : aux_sym_7303.complexDef_293) (aux_sym_5342 : aux_sym_7303.detDef_6) : aux_sym_7303.linIndepComplexDef_14 :=
  have aux_sym_6920 := AuxNs5161.H.aux_sym_6920 cn aux_sym_1771 aux_sym_10256 aux_sym_6407 aux_sym_9439 aux_sym_4091 aux_sym_8265
  AuxNs5161.H.aux_sym_1754 (Ab.H.aux_sym_10957 aux_sym_5739 aux_sym_4477 aux_sym_4363 cn mu aux_sym_9570 aux_sym_10290 aux_sym_1543 aux_sym_8848 aux_sym_8693 aux_sym_5342 (AuxNs5612.H.aux_decl_200 lv a2 aux_sym_10256 cn h_step_5116 mu aux_sym_5344 up aux_sym_8874 aux_sym_4919 aux_sym_9439 aux_sym_3011 s1)
    (AuxNs5161.H.aux_decl_300 aux_sym_1247 aux_sym_10256 mu up aux_sym_8874 fg aux_sym_9439 aux_sym_4091 aux_sym_6920 W.AuxNs3346.H.rel)) aux_sym_6920
theorem AuxNs173.aux_sym_6542 {κ : Type} {B : ℝ} {x : κ → ℂ} (h : AuxNs173 B x) : W.AuxNs173 B x := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).aux_sym_6542⟩⟩
theorem AuxNs173.aux_decl_274 {κ : Type} {B : ℝ} {x : κ → ℂ} (h : AuxNs173 B x) {n : ℕ} (l : B ≤ n) :
    x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 1 n) (s * x i) := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => P.aux_decl_274 (a.2 i) l⟩⟩
end aux_sym_6671.aux_sym_7303
