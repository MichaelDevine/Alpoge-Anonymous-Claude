module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.ConvexMeasure.TensorLiouvilleNs6ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
import Proofs.ConvexMeasure.CoreArithmeticNs2030ConvexMeasureEq
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNs924

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs3136
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ArtinGaloisNs1814

def ArtinGaloisNs976 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.IsAbsExistsPred4

theorem artin_galois_lt_lem_86 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : ArtinGaloisNs976 W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem ArtinGaloisNs976.convex_measure_prop_lem {K : Type} [Field K] {W : ConvexMeasureNs210 K} {y : W.M.F} (h : ArtinGaloisNs976 W y) (δ θ : ℝ)
    (hδ : 0 < δ) : ArtinGaloisNs976 W (y.convex_measure_prop_lem δ θ hδ) :=
  fun a => h _

theorem ArtinGaloisNs976.convex_measure_le_lem_8 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {y : W.M.F} (h : ArtinGaloisNs976 W y) (R : ℝ≥0) :
    ArtinGaloisNs976 W (y.convex_measure_le_lem_8 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.IsAbsExistsPred4
  split_ifs
  · exact W.convex_measure_mem_lem_316
  · exact h a
  · exact W.convex_measure_mem_lem_250

theorem convex_measure_exists_lem_16 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (hm : mass_2 (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : ArtinGaloisNs976 W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ ArtinGaloisNs976 W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (y.convex_measure_prop_lem (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.convex_measure_prop_lem (ε / 2) 0 hδ).convex_measure_le_lem_8 n, FilteredRingGrading.convex_measure_finite_lem_16 y 0 hδ n, (h.convex_measure_prop_lem _ _ _).convex_measure_le_lem_8 _, ?_⟩
  have h1 : dist y (y.convex_measure_prop_lem (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ y
  calc dist y ((y.convex_measure_prop_lem (ε / 2) 0 hδ).convex_measure_le_lem_8 n)
      ≤ dist y (y.convex_measure_prop_lem (ε / 2) 0 hδ) + dist (y.convex_measure_prop_lem (ε / 2) 0 hδ) ((y.convex_measure_prop_lem (ε / 2) 0 hδ).convex_measure_le_lem_8 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end ArtinGaloisNs1814

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {y z : h.W.M.F}

theorem artin_galois_eq_lem_3268 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.norm_iff_lem p).val_fld_6074 (h.W.matrix_linear_eq_lem_120 g y) = (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g ((h.norm_iff_lem p).val_fld_6074 y) := by
  have h_cont_hyp_126 : (Set.range (h.W.matrix_linear_eq_lem_120 g y).step).Finite := by
    have e : Set.range (h.W.matrix_linear_eq_lem_120 g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.convex_measure_eq_lem_2926]
    rw [e]; exact hy.image _
  have hu := (h.norm_iff_lem p).prop_fld_572 y hy
  have hw := (h.norm_iff_lem p).prop_fld_572 _ h_cont_hyp_126
  have h_step_hyp_26798 : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.core_arithmetic_eq_lem_17920 p).T.tensorPower β ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 S) ∈ (h.core_arithmetic_eq_lem_17920 p).T.C Unit :=
    fun S β => (h.core_arithmetic_eq_lem_17920 p).T.submodule_lt_lem_10 β _ ((h.core_arithmetic_eq_lem_17920 p).prop_fld_224 S).1.1
  have key : ∀ β : ℝ, (h.core_arithmetic_eq_lem_17920 p).T.tensorPower (-β) ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 ((h.W.matrix_linear_eq_lem_120 g y).step β)) =
      (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g ((h.core_arithmetic_eq_lem_17920 p).T.tensorPower (-β) ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 (y.step β))) := by
    intro β
    rw [h.W.convex_measure_eq_lem_2926, ← h.convex_measure_prop_lem_1384 p g]
    exact ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).tensorPower g (-β) _ ((h.core_arithmetic_eq_lem_17920 p).prop_fld_224 _).1.1).symm
  set u := ((h.norm_iff_lem p).val_fld_6074 y).pt.1 with h_step_hyp_27284
  set w := ((h.norm_iff_lem p).val_fld_6074 (h.W.matrix_linear_eq_lem_120 g y)).pt.1 with h_step_hyp_2108
  have coreArithmeticDef_854 : u ∈ (h.core_arithmetic_eq_lem_17920 p).T.C Unit := (h.core_arithmetic_eq_lem_17920 p).T.prop_fld_1106 Unit ((h.norm_iff_lem p).val_fld_6074 y).pt.2
  have sumDef_598 : w ∈ (h.core_arithmetic_eq_lem_17920 p).T.C Unit := (h.core_arithmetic_eq_lem_17920 p).T.prop_fld_1106 Unit ((h.norm_iff_lem p).val_fld_6074 (h.W.matrix_linear_eq_lem_120 g y)).pt.2
  have h_val_hyp_138 : w ≤ (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.core_arithmetic_eq_lem_17920 p).T.tensorPower (-β) ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 ((h.W.matrix_linear_eq_lem_120 g y).step β)) ≤ _
    rw [key, (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).val_iff_lem g (h_step_hyp_26798 _ _) coreArithmeticDef_854]
    exact hu.1 ⟨β, rfl⟩
  have h_mem_hyp_3866 : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g⁻¹ w ∈ (h.core_arithmetic_eq_lem_17920 p).T.C Unit := (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).mem g⁻¹ _ sumDef_598
  have h_sum_hyp_116 : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g u ≤ w := by
    have e := (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_iff_lem_10 g sumDef_598
    have : u ≤ (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.core_arithmetic_eq_lem_17920 p).T.tensorPower (-β) ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 (y.step β)) ≤ _
      rw [← (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).val_iff_lem g (h_step_hyp_26798 _ _) h_mem_hyp_3866, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).val_iff_lem g coreArithmeticDef_854 h_mem_hyp_3866).2 this
  have heq : w = (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g u := le_antisymm h_val_hyp_138 h_sum_hyp_116
  exact Chain2.ext (Subtype.ext heq)

theorem artin_galois_eq_lem_3554 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) :
    (h.norm_iff_lem p).nu_2 (h.W.matrix_linear_eq_lem_120 g y) = (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g ((h.norm_iff_lem p).nu_2 y) ∧
      (h.norm_iff_lem p).b (h.W.matrix_linear_eq_lem_120 g y) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n) = (h.norm_iff_lem p).b y n := by
  refine (h.norm_iff_lem p).convex_measure_eq_of_cont_lem_46 ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_5640 g) (h.W.matrix_linear_eq_lem_120 g)
    (h.W.convex_measure_eq_lem_2734 g).continuous (fun ξ y => h.W.convex_measure_eq_lem_4068 g ξ y) (fun y => ?_)
    (fun y hy => artin_galois_eq_lem_3268 h p g y hy) y n
  show h.W.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)) = (h.W.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(h.W.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem)
  rw [h.W.convex_measure_eq_lem_1200, h.W.convex_measure_eq_lem_6816]

theorem artin_galois_eq_lem_2948 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) :
    (h.norm_iff_lem p).nu_2 (h.W.matrix_linear_eq_lem_120 g y) = (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g ((h.norm_iff_lem p).nu_2 y) :=
  (artin_galois_eq_lem_3554 h p g y Chain2.o).1

theorem core_arithmetic_eq_lem_3396 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (z : h.W.M.F) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) :
    (h.norm_iff_lem p).b (h.W.matrix_linear_eq_lem_120 g z) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n) = (h.norm_iff_lem p).b z n :=
  (artin_galois_eq_lem_3554 h p g z n).2

theorem convex_measure_eq_lem_1334 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    dist ((h.norm_iff_lem p).nu_2 (h.W.F x)) ((h.norm_iff_lem p).nu_2 (h.W.F x')) = dist (h.W.F x).matrix_linear_eq_lem_3254 (h.W.F x').matrix_linear_eq_lem_3254 := by
  set v := h.norm_iff_lem p with core_arithmetic_eq_lem_15176
  have hex : ∀ {a b : h.W.M.F}, ArtinGaloisNs1814.ArtinGaloisNs976 h.W a → ArtinGaloisNs1814.ArtinGaloisNs976 h.W b → ∀ c c',
      v.IsPolynomialRingsExistsPred102 (a.step c ⊔ b.step c') = v.IsPolynomialRingsExistsPred102 (a.step c) ⊔ v.IsPolynomialRingsExistsPred102 (b.step c') := by
    intro a b ha hb c c'
    exact h.prop_fld_1974 p _ (ha c) _ (hb c')
  have ha : ArtinGaloisNs1814.ArtinGaloisNs976 h.W (h.W.F x).matrix_linear_eq_lem_3254 := fun c => ArtinGaloisNs1814.artin_galois_lt_lem_86 hx _
  have hb : ArtinGaloisNs1814.ArtinGaloisNs976 h.W (h.W.F x').matrix_linear_eq_lem_3254 := fun c => ArtinGaloisNs1814.artin_galois_lt_lem_86 hx' _
  show dist (v.val_fld_6074 (h.W.F x).matrix_linear_eq_lem_3254) (v.val_fld_6074 (h.W.F x').matrix_linear_eq_lem_3254) = _
  have IsSumZmodLePred8 : ∀ y z : h.W.M.F, dist (v.val_fld_6074 y) (v.val_fld_6074 z) ≤ dist y z := fun y z => by
    simpa using v.closed_abs_le_lem_6.dist_le_mul y z
  refine le_antisymm (IsSumZmodLePred8 _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, artin_galois_eq_lem_276⟩ := ArtinGaloisNs1814.convex_measure_exists_lem_16 v.convex_measure_eq_lem_1214 ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, cont_sum_eq_lem_2⟩ := ArtinGaloisNs1814.convex_measure_exists_lem_16 v.convex_measure_eq_lem_1214 hb (ε := ε / 4) (by positivity)
  have e := CoreArithmeticNs2030.convex_measure_eq_lem_7638 v fa fb (hex pa pb)
  have l1 := IsSumZmodLePred8 (h.W.F x).matrix_linear_eq_lem_3254 a'
  have sqrtNormIntegralDef := IsSumZmodLePred8 (h.W.F x').matrix_linear_eq_lem_3254 b'
  have t1 := dist_triangle4 (h.W.F x).matrix_linear_eq_lem_3254 a' b' (h.W.F x').matrix_linear_eq_lem_3254
  have t2 := dist_triangle4 (v.val_fld_6074 a') (v.val_fld_6074 (h.W.F x).matrix_linear_eq_lem_3254) (v.val_fld_6074 (h.W.F x').matrix_linear_eq_lem_3254) (v.val_fld_6074 b')
  have c1 := dist_comm (v.val_fld_6074 a') (v.val_fld_6074 (h.W.F x).matrix_linear_eq_lem_3254)
  have c2 := dist_comm b' (h.W.F x').matrix_linear_eq_lem_3254
  linarith

theorem convex_measure_le_lem_492 (y z : h.W.M.F) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 z) :=
  ((h.norm_iff_lem p).convex_measure_eq_zero_lem_526 y z).1

theorem combinatorics_graph_le_of_prime_lem_58 (y z : h.W.M.F) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ tensorLiouvilleDef_126 (h.primeDef_126 p y).matrix_linear_eq_lem_3254 (h.primeDef_126 p z).matrix_linear_eq_lem_3254 := by
  have e := CoreArithmeticNs2216.convex_measure_le_lem_922 (h.res p) y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254
  rw [CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838, CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838] at e
  exact e

end AnalyticZeroFree.Field.ArtinGaloisNs3136
