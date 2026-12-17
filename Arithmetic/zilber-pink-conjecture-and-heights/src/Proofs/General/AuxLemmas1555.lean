import Proofs.IntermediateField.IntermediateFieldPadicMvpoly2
import Proofs.IntermediateField.IntermediateFieldPadicMatrix
import Proofs.General.AuxLemmas1631
import Proofs.WittVector.WittPadicMvpoly3
import Proofs.MvPolynomial.MvpolyPolyMatrixMem14
import Proofs.Padic.PadicMvpolyPolyEq3
import Proofs.MvPolynomial.MvpolyPowerSeriesIdealIff
import Proofs.Polynomial.PolyPowerSeriesLocalRingExists
import Proofs.General.AuxLemmas1506
import Proofs.MvPolynomial.MvpolyMatrixDetLe37

set_option autoImplicit false
namespace aux_sym_6671.AuxNs2111.AuxNs366

theorem aux_sym_8012 (aut : aux_sym_9078.F.auxDef_11238) (fn : auxDef_5492) (aux_sym_4751 : auxDef_10135) (m0 : aux_sym_2902.aux_sym_67) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_5807 : Z.AuxNs4880) (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976)
    (aux_sym_7314 : aux_sym_4504.auxDef_6781) (tor : H.auxDef_11570) (aux_sym_1734 : AuxNs5964.auxDef_13856) (good : AuxNs5964.auxDef_1748) (sep : AuxNs5964.auxDef_13919) (h_step_18688 : AuxNs5964.detNormAevalDef) (fin : AuxNs5964.auxDef_5734) (S : aux_sym_10109)
    (env : aux_sym_4504.primeComplexDef S) (ord : AuxNs5964.auxDef_6686 S) : mvpolyAevalDef_98 S :=
  have aux_sym_8472 := M.aux_lem_4867 fn m0 (M.rep aux_sym_5807) (M.aux_lem_608 aux_sym_4751) (M.aux_sym_4327 cn aux_sym_1771)
  A.aux_lem_30158 aux_sym_6671.AuxNs3605.aux_lem_15949 tor aux_sym_1734 good aux_sym_6671.AuxNs3605.aux_lem_32149 (U.aux_sym_9226 aux_sym_7314) aux_sym_8472 S (G.aux_lem_1890 aux_sym_8421 sep h_step_18688 fin good S ord) env
    (AuxNs176.aux_sym_281 aux_sym_4504.MvpolyMatrixNs36.aux_sym_9957 aut fn good aux_sym_6671.AuxNs3605.aux_lem_15949 (U.aux_sym_9226 aux_sym_7314) aux_sym_6671.AuxNs3605.G.aux_sym_1697 U.aux_sym_6348 (aux_sym_6671.AuxNs3605.G.aux_sym_7294 aux_sym_4504.MvpolyMatrixNs36.aux_sym_9957) (M.rep aux_sym_5807)
      (M.aux_lem_608 aux_sym_4751) (M.aux_sym_8947 cn aux_sym_1771) aux_sym_8472 S env)
theorem aux_sym_3877 (aut : aux_sym_9078.F.auxDef_11238) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_6249 : aux_sym_9078.aux_sym_3096.auxDef_10730) (fn : auxDef_5492) (aux_sym_4751 : auxDef_10135) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_2616 : aux_sym_2902.aux_sym_10335)
    (sp : aux_sym_2902.auxDef_11408) (m0 : aux_sym_2902.aux_sym_67) (k : aux_sym_2902.K) (aux_sym_3262 : aux_sym_2902.auxDef_13884) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (pc : aux_sym_2902.aux_sym_5976) (aux_sym_2096 : aux_sym_2902.auxDef_9101) (aux_sym_8744 : aux_sym_2902.finrankDef_25) (aux_sym_8421 : aux_sym_2902.aux_sym_3388)
    (aux_sym_5807 : Z.AuxNs4880) (cn : aux_sym_10665.auxDef_10560) (ch : aux_sym_298.auxDef_11976) (tor : H.auxDef_11570) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (hc : Lie.aux_sym_8163) (aux_sym_6069 : Lie.auxDef_10986) (aux_sym_7269 : Top.auxDef_10264)
    (up : Top.AuxStruct134) (ext : Top.matrixSubmoduleDef_14) (aux_sym_4255 : aux_sym_3199.complexDef_83) (aux_sym_7314 : aux_sym_4504.auxDef_6781) (aux_sym_8675 : AuxNs2521.primeDef_121) (aux_sym_1734 : AuxNs5964.auxDef_13856) (good : AuxNs5964.auxDef_1748) (sep : AuxNs5964.auxDef_13919)
    (h_step_18688 : AuxNs5964.detNormAevalDef) (fin : AuxNs5964.auxDef_5734) (ty : AuxNs5964.polyPrimeComplexDef_3) (S : aux_sym_10109) (env : aux_sym_4504.primeComplexDef S) (ord : AuxNs5964.auxDef_6686 S) (aux_sym_7933 : AuxNs2424.auxDef_591 S) : AuxNs2521.mvpolySubmoduleComplexDef_9 S :=
  aux_sym_10769.K.aux_sym_3877 hc aux_sym_6069 ext aux_sym_7269 up aux_sym_9735 aux_sym_4255 aux_sym_6249 sp aux_sym_8421 aux_sym_4751 aux_sym_8675 aux_sym_1734 fin good h_step_18688 ty (aux_sym_10769.K.aux_sym_10861 aux_sym_1524 aux_sym_2616 aux_sym_10256 aux_sym_5655 sp m0 k aux_sym_3262 aux_sym_1771 pc aux_sym_2096 aux_sym_8744 aux_sym_8421 fn) S aux_sym_7933
    (aux_sym_8012 aut fn aux_sym_4751 m0 aux_sym_8421 aux_sym_5807 cn ch aux_sym_7314 tor aux_sym_1734 good sep h_step_18688 fin S env ord)

end aux_sym_6671.AuxNs2111.AuxNs366
