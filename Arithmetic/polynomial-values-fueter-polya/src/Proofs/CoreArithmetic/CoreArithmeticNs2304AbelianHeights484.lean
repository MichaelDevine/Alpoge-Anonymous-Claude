import Proofs.MatrixLinear.CombinatoricsGraphNs610WittSubspaceLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610AbsLe2018
import Proofs.ArtinGalois.CombinatoricsGraphNs610ExpansionDerivEq262
import Proofs.ArtinGalois.CombinatoricsGraphNs610ArtinGaloisMem
import Proofs.ArtinGalois.CombinatoricsGraphNs610ArtinGaloisEq
import Proofs.MatrixLinear.CombinatoricsGraphNs610MatrixLinearNs1788
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610ArtinGaloisEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610ArtinGaloisEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610FieldMatrixLinearStruct354
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610SmallMatrixLinearStruct354
import Proofs.CoreArithmetic.CombinatoricsGraphNs610MatrixLinearMem
import Proofs.WittSubspace.CombinatoricsGraphNs610MvpolyPolyStruct312
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610LogNorm2
import Proofs.WittSubspace.CombinatoricsGraphNs610LogHeightLog
import Proofs.AbelianHeights.CombinatoricsGraphNs610LineAbelianHeightsLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610LogHeightFinrank
import Proofs.PolynomialRings.CombinatoricsGraphNs610MatrixLinearLe
import Proofs.PolynomialRings.CombinatoricsGraphNs610PolynomialRings280
import Proofs.PolynomialRings.CombinatoricsGraphNs610NatDegTot
import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic3732
import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1850
import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1192
import Proofs.ArtinGalois.CoreArithmeticNs2430InjEq346
import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolyEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolySupp
import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolyEq
import Proofs.ArtinGalois.CoreArithmeticNs2430EmbeddingArtinGaloisEq
import Proofs.PolynomialRings.CoreArithmeticNs2430PolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs38CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2208CoreArithmetic480
import Proofs.CoreArithmetic.CoreArithmeticNs2632CoreArithmeticEq
import Proofs.WittSubspace.CorollariesWittSubspaceExists
import Proofs.CoreArithmetic.AbelianHeightsRootsNsCoreArithmeticEq
import Proofs.CombinatoricsGraph.AbelianHeightsRootsNsCombinatoricsGraphEq
import Proofs.WittSubspace.AbelianHeightsRootsNsLocalCardLtPred14
import Proofs.AbelianHeights.CombinatoricsGraphNs610NatDegAbs
import Proofs.ArtinGalois.WittSubspaceNs60SubmoduleCoeffWitt
import Proofs.CombinatoricsGraph.WittSubspaceNs60CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.WittSubspaceNs60MvpolyPoly692
import Proofs.CoreArithmetic.WittSubspaceNs60CoeffExists20
import Proofs.CombinatoricsGraph.WittSubspaceNs60MvpolyPoly778
import Proofs.ArtinGalois.WittSubspaceNs60NatDegLe
import Proofs.CombinatoricsGraph.WittSubspaceNs60FieldMvpolyPoly4

namespace Arithmetic2.CoreArithmeticNs2304
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.AbelianHeightsRootsNs Corollaries Corollaries.Curves Corollaries.CoreArithmeticNs1128 Corollaries.CombinatoricsGraphNs610

def abelianHeightsDef_484 : ℕ → ℕ := jump^[22] fun b => ack (4 * b + 21) (b + 5)

theorem computable_eq_lem_1346 : abelianHeightsDef_484 = jump^[7] (jump^[6] linearRecurrenceDef_166) := by
  rw [abelianHeightsDef_484, linearRecurrenceDef_166, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem computable_eq_lem_1298 : Computable abelianHeightsDef_484 := by
  rw [computable_eq_lem_1346]
  exact CoreArithmeticNs2632.computable_eq_lem_994 linear_recurrence_eq_lem_118
    (CoreArithmeticNs2632.computable_eq_lem_994 linear_recurrence_eq_lem_118 (computable_eq_lem_470 linear_recurrence_eq_lem_118) 6) 7

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 :=
  ⟨submodule_le_lem_266, combinatorics_graph_eq_lem_238, combinatorics_graph_prop_lem_1260, artin_galois_eq_lem_8032, artin_galois_prop_lem_2574, artin_galois_exists_lem_316, matrix_linear_eq_lem_7414, nat_deg_le_lem_100,
    combinatorics_graph_eq_lem_4324, combinatorics_graph_eq_lem_3346, combinatorics_graph_eq_lem_5866, abelian_heights_eq_lem_1718, coeff_exists_lem_20, card_le_lem_548, card_le_lem_4, witt_subspace_prop_lem_102,
    abelian_heights_prop_lem_418, combinatorics_graph_prop_lem_480, polynomial_rings_prop_lem_230, polynomial_rings_prop_lem_710, polynomial_rings_prop_lem_1828⟩

theorem core_arithmetic_le_lem_4746 : WittSubspaceNs60.WittSubspaceNs1034 :=
  ⟨WittSubspaceNs60.artin_galois_eq_lem_3118, WittSubspaceNs60.schemes_curves_eq_lem_4016, WittSubspaceNs60.convex_measure_prop_lem_1778, WittSubspaceNs60.coeff_exists_lem_20, WittSubspaceNs60.combinatorics_graph_prop_lem_72,
    WittSubspaceNs60.poly_prop_lem_4, WittSubspaceNs60.combinatorics_graph_prop_of_poly_lem⟩

theorem computable_le_lem_6 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (i b : ℕ) : G b ≤ jump^[i] G b := by simpa using h.core_arithmetic_le_lem_2706 0 i b

section
variable {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (frames : IsMvpolyPolyInfPlaceLePred G G)
include h frames

theorem core_arithmetic_eq_lem_8266 : CoreArithmeticNs3494 (jump^[6] G) IsWittSubspaceLePred134 := fun _ hG =>
  (core_arithmetic_eq_lem_21792 ⟨h, fun b => (h.core_arithmetic_le_lem_2706 1 5 b).trans (hG b)⟩).2 frames

theorem core_arithmetic_eq_lem_15182 : CoreArithmeticNs3494 (jump^[6] G) IsFinrankNcardAbsEqZeroPred := fun _ hG =>
  ((CoreArithmeticNs2632.core_arithmetic_eq_lem_16028 _ _ ⟨h.abs_le_lem_2052 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((core_arithmetic_eq_lem_21792 ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem core_arithmetic_eq_lem_5256 : CoreArithmeticNs3494 (jump^[6] (jump^[6] G)) PolynomialRingsNs1882 :=
  core_arithmetic_prop_lem_2590.polynomialRingsDef_430 artin_galois_eq_lem_1848 CoreArithmeticNs2208.core_arithmetic_eq_lem_21864.2 witt_subspace_ne_zero_lem_176
    (core_arithmetic_eq_lem_19354 inj_eq_lem_144 witt_subspace_eq_lem_410) combinatorics_graph_eq_lem_3114 (h.abs_le_lem_2052 6) (core_arithmetic_eq_lem_8266 h frames) (core_arithmetic_eq_lem_15182 h frames)

theorem core_arithmetic_eq_lem_19748 : CoreArithmeticNs3494 (jump^[3] (jump^[2] (jump^[6] G))) WittSubspaceNs60.CombinatoricsGraphFieldNs8 := by
  have g := h.abs_le_lem_2052 6
  have fibre := core_arithmetic_eq_lem_8266 h frames
  have CombinatoricsGraphNs350 := core_arithmetic_eq_lem_15182 h frames
  generalize jump^[6] G = H at g fibre CombinatoricsGraphNs350
  have j₀ : CoreArithmeticNs78 1 H (jump^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : CoreArithmeticNs78 1 (jump^[1] H) (jump^[2] H) := CoreArithmeticNs2632.witt_subspace_prop_lem_260 g 1 1 0
  have facts := combinatorics_graph_eq_lem_3114 _ _ j₀.lift
  exact core_arithmetic_le_lem_4746.IsValAbsExistsPred6 CoreArithmeticNs2208.core_arithmetic_eq_lem_21864.2 artin_galois_eq_lem_8032
    (artin_galois_prop_lem_2574 artin_galois_eq_lem_1848 CoreArithmeticNs2208.core_arithmetic_eq_lem_21864.2) artin_galois_exists_lem_316 (matrix_linear_eq_lem_7414 artin_galois_eq_lem_1848)
    (core_arithmetic_eq_lem_19354 inj_eq_lem_144 witt_subspace_eq_lem_410) (g.abs_le_lem_2052 2) (combinatorics_graph_prop_lem_1260 _ _ j₁ facts (combinatorics_graph_eq_lem_238 _ _ j₀.lift))
    (witt_subspace_prop_lem_102 card_le_lem_4 _ _ j₁.lift facts (card_le_lem_548 witt_subspace_ne_zero_lem_176 _ (fibre _ (computable_le_lem_6 g 1))))
    fun _ hG => CombinatoricsGraphNs350 _ fun b => (computable_le_lem_6 g 2 b).trans (hG b)

theorem core_arithmetic_eq_lem_18514 : PolynomialRingsNs1882 (jump^[7] (jump^[6] G)) := core_arithmetic_eq_lem_5256 h frames _ ((h.abs_le_lem_2052 6).core_arithmetic_le_lem_2706 6 1)

theorem core_arithmetic_exists_lem_140 : WittSubspaceNs60.CombinatoricsGraphFieldNs8 (jump^[7] (jump^[6] G)) :=
  core_arithmetic_eq_lem_19748 h frames _ fun b => by
    rw [← Function.iterate_add_apply jump 3 2]
    exact (h.abs_le_lem_2052 6).core_arithmetic_le_lem_2706 5 2 b

theorem core_arithmetic_exists_lem_1360 {W : ℕ → ℕ} (fibre : IsWittSubspaceEqPred96 W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (jump^[7] (jump^[6] G)) ∧ IsWittSubspaceEqPred96 G' ∧ PolynomialRingsNs1882 G' :=
  ⟨jump^[6] (jump^[6] G), CoreArithmeticNs78.lift (i := 0) (CoreArithmeticNs2632.witt_subspace_prop_lem_260 (h.abs_le_lem_2052 6) 6 1 0),
    Integral.artin_galois_le_lem_1822 fibre fun b => (hW b).trans ((computable_le_lem_6 h 6 b).trans (computable_le_lem_6 (h.abs_le_lem_2052 6) 6 b)),
    core_arithmetic_eq_lem_5256 h frames _ fun _ => le_rfl⟩
end

theorem core_arithmetic_le_lem_3144 (b : ℕ) : computableDef_30 b ≤ linearRecurrenceDef_166 b := by
  have w := CoreArithmeticNs2208.core_arithmetic_eq_lem_6692
  have v : ∀ b, VojtaEffective.vojtaConst b ≤ ack 12 (b + 5) := fun b => by rw [VojtaEffective.vojtaConst]; exact combinatorics_graph_le_lem_2446 b
  have d : CoreArithmeticNs3170 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((core_arithmetic_eq_lem_9540.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((computable_le_lem_6 w.1 1 b).trans (w.2 b)).trans ?_
  rw [CoreArithmeticNs2208.coreArithmeticDef_480, linearRecurrenceDef_166]
  exact le_trans (ack_le_ack (by omega) le_rfl) (computable_le_lem_6 d 9 b)

theorem polynomialRingsDef_430 : PolynomialRingsNs1882 abelianHeightsDef_484 := by
  rw [computable_eq_lem_1346]
  exact core_arithmetic_eq_lem_18514 CoreArithmeticNs2208.core_arithmetic_eq_lem_15828 CoreArithmeticNs1712.core_arithmetic_eq_lem_23408.1

theorem IsValAbsExistsPred6 : WittSubspaceNs60.CombinatoricsGraphFieldNs8 abelianHeightsDef_484 := by
  rw [computable_eq_lem_1346]
  exact core_arithmetic_exists_lem_140 CoreArithmeticNs2208.core_arithmetic_eq_lem_15828 CoreArithmeticNs1712.core_arithmetic_eq_lem_23408.1

open TorusFourierNs28.CoreArithmeticNs2430 in
theorem abelianHeightsDef_100 : IsNcardExistsPred36 abelianHeightsDef_484 :=
  core_arithmetic_prop_lem_3732 _ polynomialRingsDef_430 core_arithmetic_eq_lem_10088 core_arithmetic_le_lem_2438 core_arithmetic_eq_lem_2656 artin_galois_eq_lem_6676 polynomial_rings_eq_lem_3262
    mvpoly_poly_supp_eq_lem_8 polynomial_rings_eq_lem_3714 nat_deg_eq_zero_lem polynomial_rings_le_lem_1576

theorem core_arithmetic_eq_lem_13418 : ∃ G, Lift G abelianHeightsDef_484 ∧ IsWittSubspaceEqPred96 G ∧ PolynomialRingsNs1882 G := by
  rw [computable_eq_lem_1346]
  exact core_arithmetic_exists_lem_1360 CoreArithmeticNs2208.core_arithmetic_eq_lem_15828 CoreArithmeticNs1712.core_arithmetic_eq_lem_23408.1 core_arithmetic_eq_lem_14172 core_arithmetic_le_lem_3144

theorem core_arithmetic_eq_lem_5150 : TorusFourierNs28.PolynomialRingsNs2332.IsCardAbsLePred16 abelianHeightsDef_484 :=
  have ⟨G, lift, fibre, polynomial_rings_mem_of_has_deriv_deriv_lem⟩ := core_arithmetic_eq_lem_13418
  TorusFourierNs28.MatrixLinearNs38.core_arithmetic_prop_lem_3112 G _ lift fibre polynomial_rings_mem_of_has_deriv_deriv_lem

end Arithmetic2.CoreArithmeticNs2304
