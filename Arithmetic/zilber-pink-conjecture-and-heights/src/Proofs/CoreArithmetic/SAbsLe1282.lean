import Proofs.CombinatoricsGraph.SCoreArithmeticLe
import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.S
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1036
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

theorem abs_le_lem_1282 {g R : ℕ} (hR : ContainsSpecialLinear R) (h : g ≤ R) : MatrixLinearNs2372.N.zmodZmodDef g ≤ E 1 R := by
  have a : Le 0 R g := .coreArithmeticDef_56 h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .core_arithmetic_eq_lem_126 (by omega)
  have n1 := n 1 (by omega)
  have polynomial_rings_not_lem_24 := n 2 (by omega)
  exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR ((core_arithmetic_le_lem_90 polynomial_rings_not_lem_24 (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (core_arithmetic_eq_lem_16174 (ad a n1) polynomial_rings_not_lem_24) (core_arithmetic_eq_lem_16174 (n 4 (by omega)) a))
    (ad (core_arithmetic_eq_lem_16174 (ad polynomial_rings_not_lem_24 (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 polynomial_rings_not_lem_24 (core_arithmetic_eq_lem_16174 a polynomial_rings_not_lem_24)) (core_arithmetic_eq_lem_16174 polynomial_rings_not_lem_24 a))) a) n1))).mono (by norm_num))

theorem core_arithmetic_eq_lem_14800 (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (h : IsSubmoduleAbsIffPred2) : IsCombinatoricsGraphExistsPred6 := fun g M lv r R scheme_eq_lem_284 => by
  have hR : ContainsSpecialLinear R := (lv.absProdDef_2.E 95).mono scheme_eq_lem_284.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans scheme_eq_lem_284.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / MatrixLinearNs2372.N.zmodZmodDef g) (by unfold MatrixLinearNs2372.N.zmodZmodDef; positivity) (E 1 R) (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg)
    (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 ((Nat.le_add_left _ _).trans scheme_eq_lem_284.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (abs_le_lem_1282 hR hg))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at e1
  refine ⟨e, e1.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (combinatoricsGraphDef_88 g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem core_arithmetic_prop_lem_672 (f : CoreArithmeticNs1418.SchemesCurvesNs450) (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (cn : IsMvpolyPolyTotDegEqZeroPred) (al : IsMvpolyPolyFinrankLePred10 6)
    (ms : IsSubmoduleAbsIffPred2) : IsNcardAbsLePred32 := combinatorics_graph_prop_lem_998 f G l b combinatoricsGraphDef_88 artinGaloisDef_1108 cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (core_arithmetic_eq_lem_14800 combinatoricsGraphDef_88 ms)

end ArtinGaloisNs298.S
