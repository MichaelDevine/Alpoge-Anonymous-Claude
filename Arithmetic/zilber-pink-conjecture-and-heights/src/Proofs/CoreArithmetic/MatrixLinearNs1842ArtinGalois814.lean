import Proofs.ArtinGalois.MatrixLinearNs1842NcardExistsPred50
import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4

set_option autoImplicit false
namespace OptimalSubvarieties.MatrixLinearNs1842
theorem artin_galois_prop_lem_814 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (wt : CoreArithmeticNs3752) (h0 : CardStruct) (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (al : IsMvpolyPolyFinrankLePred10 8) (val_fld_6344 : IsMatrixExistsPred72 8) :
    ArtinGaloisNs298.IsWittSubspaceEqPred1548 :=
  artin_galois_prop_lem_3052 G l b.val_fld_656 wt h0 (fun g M lv => ⟨_, _, (artinGaloisDef_1108 g M (lv.mono (by norm_num) le_rfl)).good⟩) al val_fld_6344 (combinatorics_graph_eq_lem_5040 G l b artinGaloisDef_1108) (matrix_linear_prop_lem_1622 l)
end OptimalSubvarieties.MatrixLinearNs1842
