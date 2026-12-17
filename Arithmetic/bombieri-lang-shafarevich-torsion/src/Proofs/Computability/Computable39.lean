module

public import Proofs.General.AuxLemmas386
public import Proofs.Computability.Computable46
public import Proofs.Complex.ComplexComputableFinset3
public import Proofs.WittVector.WittMvpolyPoly8
public import Proofs.General.AuxLeLemmas17
public import Proofs.MvPolynomial.Mvpoly10
public import Proofs.MvPolynomial.MvpolyMatrixDet99
public import Proofs.MvPolynomial.MvpolyIdealRingHom6
public import Proofs.MvPolynomial.MvpolyPolySubmodule
public import Proofs.MvPolynomial.MvpolyIdealFinsetLe
public import Proofs.General.AuxLemmas375
public import Proofs.Measure.MeasureDerivationMvpolyLe
public import Proofs.MvPolynomial.MvpolyIdealCard2
public import Proofs.Finset.FinsetSum
public import Proofs.Computability.ComputableFinsetSum2
public import Proofs.Matrix.MatrixSubmoduleSubfield
public import Proofs.Computability.Computable41
public import Proofs.Ideal.IdealAlgHomComputable

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

theorem aux_lem_24823 : AuxNs110.auxDef_6465 (fun g => 4 * aux_sym_10477 g) aux_sym_4217 := by
  intro g
  have hpos : 0 < aux_sym_10477 g := by unfold aux_sym_10477 auxDef_565; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : aux_sym_10477 g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact aux_eq_zero_lem_587 (aux_lem_12276 hM h4 hle) d F hF h

def aux_sym_7512 (g : ℕ) : ℕ := auxDef_4180 g * (4 * aux_sym_10477 g * (4 * aux_sym_10477 (g + 1)))

def aux_decl_968 (g M : ℕ) : ℕ := finsetSumDef_94 (AuxNs110.finsetSumDef_90 aux_sym_4217) (g + M)

theorem computable_lem_21 (size : ∀ G G', AuxNs156 3 G G' → AuxNs32.AuxNs263 G') (hn : AuxNs32.auxDef_12386) :
    auxDef_7674 aux_sym_7512 aux_decl_968 aux_decl_968 (fun g M _ => 2 * aux_decl_968 g M) ∧
      Computable (finsetSumDef_94 (AuxNs110.finsetSumDef_90 aux_sym_4217)) :=
  (aux_lem_25243 (aux_sym_6476 size hn aux_sym_5167.AuxStruct51.aux_sym_1529) aux_sym_5167.AuxStruct51.aux_sym_1529 aux_lem_28902 aux_lem_13893 aux_lem_17972 aux_decl_605
    aux_lem_29766 aux_lem_24030 aux_decl_744 aux_lem_14791 aux_sym_50 aux_lem_13202 auxDef_4180 _ _ aux_le_lem_3910
    (AuxNs110.aux_lem_3512 aux_lem_24823)).imp_right
      fun h => h AuxNs110.computable_lem_460

theorem computable_lem_583 : Computable aux_sym_7512 :=
  Primrec.nat_mul.to_comp.comp computable_lem_551 (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) computable_lem_532)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computable_lem_532.comp Computable.succ)))

theorem aux_lem_14708 (size : ∀ G G', AuxNs156 3 G G' → AuxNs32.AuxNs263 G') (hn : AuxNs32.auxDef_12386) :
    computableDef_105 := by
  obtain ⟨h, hc⟩ := computable_lem_21 size hn
  have hb : Computable₂ aux_decl_968 := hc.comp Primrec.nat_add.to_comp
  exact ⟨aux_sym_7512, aux_decl_968, aux_decl_968, fun g M _ => 2 * aux_decl_968 g M, computable_lem_583,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem aux_lem_17642 : auxDef_8392 auxDef_4180 := fun g hg =>
  ⟨by unfold auxDef_4180; omega, fun M hM hdvd =>
    (aux_le_lem_819 g hg M hM
      ((by unfold auxDef_4180; omega : aux_sym_10477 g ≤ auxDef_4180 g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
