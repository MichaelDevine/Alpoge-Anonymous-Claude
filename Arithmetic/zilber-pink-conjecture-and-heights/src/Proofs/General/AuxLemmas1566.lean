import Proofs.Matrix.MatrixDetFinrank23
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly166
import Proofs.MvPolynomial.MvpolyPolySubmodule48
import Proofs.Matrix.MatrixComplexFilter5
import Proofs.Polynomial.PolyMatrixFinrank4
import Proofs.General.AuxLemmas1585

set_option autoImplicit false
namespace aux_sym_4729.AuxNs301.C
open aux_sym_6671 AuxNs4961 aux_sym_9728
theorem aux_lem_72 (aut : aux_sym_9078.F.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6806 : aux_sym_10278.aux_sym_8323) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_3955 : AuxStruct23.complexDerivDistDef_18) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (S : aux_sym_10109) : AuxNs301.auxDef_1718 S :=
    fun n R aux_sym_8675 hn ⟨_, a₀, nu⟩ ⟨_, a₁, ch⟩ ⟨_, a₂, ta⟩ => by
  have r := aux_lem_12336 aux_sym_10256
  have b : auxDef_4428 S := aux_lem_23248 S aux_sym_10256 aux_lem_25642
  obtain ⟨_, p, aux_sym_8905⟩ := aux_sym_6966.Q.aux_le_lem_8256 aux_sym_8675 cn aux_sym_6806 aux_sym_1771 a₀ a₁ a₂ nu ch ta
  obtain ⟨_, q, cl⟩ := aux_sym_9728.A.aux_le_lem_3942 aux_sym_8675 cn aux_sym_1771 r b hn
  have t : 2 * n ≤ A 1 R := aux_sym_255 aux_sym_8675 (aux_sym_2745 aux_sym_8675 (by decide)) hn
  exact aux_decl_311 (aux_sym_9728.A.aux_le_lem_6788 (aux_sym_7269 (j := 12) aux_sym_8675) aux_sym_9728.A.aux_sym_9991 (aux_lem_31235 E.MeasurableMeasureNs2.aux_sym_5903 aux_sym_9728.A.aux_sym_6199) aux_lem_25370 (aux_lem_32649 aux_sym_9728.A.aux_sym_6199 aux_lem_4792) r b
    aux_lem_16644 (aux_lem_29239 S) (aux_sym_9728.A.aux_decl_369 aut cn aux_sym_1771 r b) (C₂ := 2 * n + 8) (aux_sym_151 hn) (up (ad aux_sym_8675 t (aux_sym_2745 aux_sym_8675 (by decide)))) (up q) (up t) p
    (fun e => aux_sym_9728.A.aux_lem_2387 aux_sym_9728.A.fin (aux_sym_9728.A.aux_sym_10982 aux_sym_9728.A.aux_sym_6199 aux_sym_9728.A.fin (G.aux_sym_6563 H.aux_sym_4750)) (aux_lem_16058 e)) (fun _ _ => by omega) cl
    (aux_sym_9728.A.aux_lem_20760 aux_lem_21882 r b aux_lem_16644 (aux_lem_29239 S) (aux_sym_9728.A.aux_decl_380 aux_sym_3955 aux_sym_1771 aux_sym_10256 aux_sym_5791 r) n) aux_sym_8905)
theorem aux_sym_2886 (pf : aux_sym_6966.aux_sym_7729) (aux_sym_2141 : aux_sym_6966.aux_sym_8139) (aux_sym_10475 : aux_sym_6966.complexDef_552) (aux_sym_10011 : aux_sym_6966.auxDef_10340) (aux_sym_8472 : aux_sym_6966.auxDef_5913) (pl : aux_sym_6966.auxDef_1957) (S : aux_sym_10109) : AuxNs301.auxDef_6592 S :=
    fun D n R cr aux_sym_8675 hn ⟨_, a₁, aux_sym_6602⟩ ⟨_, a₂, aux_sym_3354⟩ ⟨_, a₃, hk⟩ =>
  have t : ∀ {j}, 2 ≤ A j R := aux_sym_2745 aux_sym_8675 (by decide)
  aux_decl_311 (aux_sym_6966.Q.aux_le_lem_2905 (aux_sym_7269 (j := 4) aux_sym_8675) S X.aux_sym_10691 aux_lem_16644 pl aux_sym_6966.Q.aux_sym_205 W.MvpolyPolyNs67.aux_lem_9000 cr (aux_sym_151 hn) (aux_sym_151 a₁) (aux_sym_151 a₂)
    (ad aux_sym_8675 (ad aux_sym_8675 (aux_sym_255 aux_sym_8675 t (aux_sym_9569 aux_sym_8675 (aux_sym_151 hn) t)) (aux_sym_255 aux_sym_8675 t (aux_sym_151 a₃))) (aux_sym_2745 aux_sym_8675 (by decide))) aux_sym_6602 aux_sym_3354
    (aux_sym_6966.Q.aux_lem_5256 S pf aux_sym_2141 aux_sym_10475 aux_sym_10011 aux_sym_6966.Q.aux_sym_205 aux_sym_8472 hk))
end aux_sym_4729.AuxNs301.C
