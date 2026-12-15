module

public import Proofs.ArtinGalois.ArtinGaloisNs748BlockArtinGaloisMem
public import Proofs.ConvexMeasure.FieldIntegrableLe2
public import Proofs.ArtinGalois.FieldIdealZmod
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MatrixLinearStateNs

variable {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} (s : MatrixLinearStateNs h p)

def core_arithmetic_eq_lem_17920 : TensorLiouvilleNs6 L (𝓞 L) h.W.M p.1.P p.1.prime_eventually_lem :=
  ((h.core_arithmetic_eq_lem_17920 p).core_arithmetic_prop_lem_1400 s.IsConvexMeasureExistsPred2.pt.1 s.artin_galois_mem_lem_414.2).comp (computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt))
    (combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h.toExt))

def arithmeticAction : s.core_arithmetic_eq_lem_17920.T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) := coreArithmeticDef_1380 s.artin_galois_mem_lem_414.2 (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) IsCoreArithmeticEqPred10 s.polynomial_rings_exists_lem

theorem convex_measure_prop_lem_1384 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.arithmeticAction.app g (s.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 S) = s.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 ((h.W.act.hom g).app κ S) := by
  have hΛ := s.artin_galois_mem_lem_414.2
  have hcp : (computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (IsCoreArithmeticEqPred10 g)).app κ ((computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)).app κ S) :=
    (combinatorics_graph_mem_lem_390 h.W (artin_galois_eq_lem_2234 h.toExt)).choose_spec.2.2 g S
  show (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app (IsCoreArithmeticEqPred10 g) (IsConvexMeasureLePred106 hΛ ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 ((computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)).app κ S))) =
    IsConvexMeasureLePred106 hΛ ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 ((computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.convex_measure_prop_lem_1384 p (IsCoreArithmeticEqPred10 g)]
  have hX : (h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 ((computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)).app κ S) ∈ (h.core_arithmetic_eq_lem_17920 p).T.C κ :=
    ((h.core_arithmetic_eq_lem_17920 p).prop_fld_224 _).1.1
  unfold IsConvexMeasureLePred106
  rw [(h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_prop_lem_8 (IsCoreArithmeticEqPred10 g) ((h.core_arithmetic_eq_lem_17920 p).T.prop_fld_1106 κ (convex_measure_mem_lem_88 hΛ κ)) ((h.core_arithmetic_eq_lem_17920 p).T.submodule_lt_lem_10 _ _ hX),
    (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).tensorPower (IsCoreArithmeticEqPred10 g) _ _ hX, core_arithmetic_mem_lem_1200 hΛ (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) (s.polynomial_rings_exists_lem g) κ]

theorem artin_galois_mem_of_matrix_lem_14 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.core_arithmetic_eq_lem_17920.T.C κ, s.arithmeticAction.app g (s.core_arithmetic_eq_lem_17920.polynomial_rings_le_of_nat_deg_lem t S) = s.core_arithmetic_eq_lem_17920.polynomial_rings_le_of_nat_deg_lem t (s.arithmeticAction.app g S) := by
  intro S hS
  exact h.artin_galois_mem_of_matrix_lem_14 p (IsCoreArithmeticEqPred10 g) t S hS

theorem abs_le_lem_580 : ∃ (R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct p.1.P)) (Z : CoreArithmeticNs2216 s.core_arithmetic_eq_lem_17920 p.1.ι R) (matrixLinearDef_978 : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) R),
    ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (matrixLinearDef_978.hom g).app κ (Z.red S) := by
  haveI : p.1.prime_eventually_lem.IsMaximal := (ideal_prop_of_zmod_lem (p.1.P : ℕ) p.1.ι).1
  exact abelian_heights_prop_of_mvpoly_poly_lem_34 s.core_arithmetic_eq_lem_17920 p.1.ι rfl s.arithmeticAction (⟨h.W.act, h.W.prop_fld_1460⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) h.W.M)
    s.convex_measure_prop_lem_1384 s.artin_galois_mem_of_matrix_lem_14

def IsTensorLiouvilleLtPred (y : h.W.M.F) : ℝ := (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y.matrix_linear_eq_lem_3254) s.IsConvexMeasureExistsPred2

namespace ArtinGaloisNs924

theorem artin_galois_eq_lem_7346 {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : y.matrix_linear_eq_lem_3254 = y := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [hy, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]

theorem artin_galois_eq_lem_8394 (y : h.W.M.F) (c : ℝ) :
    (injDef_80 h.toExt).φ (y.convex_measure_eq_lem_126 c) = ((injDef_80 h.toExt).φ y).convex_measure_eq_lem_126 c :=
  FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => by
    simp only [injDef_80, IsCombinatoricsGraphMemPred4, ConvexMeasureNs826.convex_measure_eq_lem_6416, FilteredRingGrading.convex_measure_eq_zero_lem_412]

theorem artin_galois_eq_lem_8286 (y : h.W.M.F) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) :
    (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y.matrix_linear_eq_lem_3254) n = (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y) n := by
  have e : y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) := rfl
  rw [e, artin_galois_eq_lem_8394]
  have := (h.norm_iff_lem p).convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) ((injDef_80 h.toExt).φ y) n
  simpa using this

theorem artin_galois_eq_zero_lem_862 {n : s.core_arithmetic_eq_lem_17920.norm_iff_lem.T.toConvexMeasureNs1682.X} (hn : s.core_arithmetic_eq_lem_17920.norm_iff_lem.convex_measure_eq_lem_7024 n = 0) :
    (h.norm_iff_lem p).convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n) = 0 := by
  have hΛ : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 s.IsConvexMeasureExistsPred2.pt.1 = 0 := s.artin_galois_mem_lem_414.1
  have e : ((h.core_arithmetic_eq_lem_17920 p).T.core_arithmetic_prop_lem_1400 s.IsConvexMeasureExistsPred2.pt.1 s.artin_galois_mem_lem_414.2).toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 := hn
  rw [card_eq_lem_20 s.artin_galois_mem_lem_414.2 n.pt.2, hΛ] at e
  have ht : (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n).pt.1 = n.pt.1 := convex_measure_eq_lem_2320 s.artin_galois_mem_lem_414.2 n
  show (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n).pt.1 = 0
  calc (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n).pt.1 = (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem artin_galois_eq_lem_2986 (y : h.W.M.F) {n : s.core_arithmetic_eq_lem_17920.norm_iff_lem.T.toConvexMeasureNs1682.X} (hn : s.core_arithmetic_eq_lem_17920.norm_iff_lem.convex_measure_eq_lem_7024 n = 0) :
    s.core_arithmetic_eq_lem_17920.norm_iff_lem.b y n = (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y) (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n) -
      (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y) s.IsConvexMeasureExistsPred2 := by
  have e1 := core_arithmetic_eq_lem_18602 ((h.core_arithmetic_eq_lem_17920 p).core_arithmetic_prop_lem_1400 s.IsConvexMeasureExistsPred2.pt.1 s.artin_galois_mem_lem_414.2) (computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt))
    (combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h.toExt)) y n
  have e2 := convex_measure_eq_lem_1288 s.artin_galois_mem_lem_414.2 s.artin_galois_mem_lem_414.1 ((injDef_80 h.toExt).φ y) (artin_galois_eq_zero_lem_862 s hn)
  have matrix_linear_eq_lem_9940 : (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2).symm (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n) = n := (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.core_arithmetic_eq_lem_17920 p).core_arithmetic_prop_lem_1400 s.IsConvexMeasureExistsPred2.pt.1 s.artin_galois_mem_lem_414.2).norm_iff_lem.b ((injDef_80 h.toExt).φ y)) matrix_linear_eq_lem_9940.symm

end ArtinGaloisNs924

theorem poly_eq_lem_2 : ∀ x x' : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → FilteredRingGrading.ConvexMeasureShiftNs (h.W.F x) (h.W.F x') →
    ∀ n : s.core_arithmetic_eq_lem_17920.norm_iff_lem.T.toConvexMeasureNs1682.X, s.core_arithmetic_eq_lem_17920.norm_iff_lem.convex_measure_eq_lem_7024 n = 0 →
      s.core_arithmetic_eq_lem_17920.norm_iff_lem.b (h.W.F x) n + s.core_arithmetic_eq_lem_17920.norm_iff_lem.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' h_eq_hyp_3362 n hn
  rw [ArtinGaloisNs924.artin_galois_eq_lem_2986 s _ hn, ArtinGaloisNs924.artin_galois_eq_lem_2986 s _ hn]
  have h1 := artin_galois_le_lem_2278 (h := h) (p := p) hx hx' h_eq_hyp_3362 _ (ArtinGaloisNs924.artin_galois_eq_zero_lem_862 s hn)
  have h2 := s.artin_galois_le_lem_2852 hx hx' h_eq_hyp_3362
  linarith

theorem artin_galois_eq_lem_9852 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) : s.IsTensorLiouvilleLtPred (g • y) = s.IsTensorLiouvilleLtPred y := by
  have e1 : (g • y).matrix_linear_eq_lem_3254 = g • y.matrix_linear_eq_lem_3254 := by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14]
    unfold FilteredRingGrading.matrix_linear_eq_lem_3254
    rw [h.W.convex_measure_eq_lem_1200, h.W.convex_measure_eq_lem_6816]
  have e2 : (injDef_80 h.toExt).φ (g • y.matrix_linear_eq_lem_3254) = IsCoreArithmeticEqPred10 g • (injDef_80 h.toExt).φ y.matrix_linear_eq_lem_3254 :=
    combinatorics_graph_eq_lem_3776 _ g y.matrix_linear_eq_lem_3254
  have hfix : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 (IsCoreArithmeticEqPred10 g) s.IsConvexMeasureExistsPred2 = s.IsConvexMeasureExistsPred2 := Chain2.ext (Subtype.ext (s.polynomial_rings_exists_lem g))
  have := ConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 h p (IsCoreArithmeticEqPred10 g) ((injDef_80 h.toExt).φ y.matrix_linear_eq_lem_3254) s.IsConvexMeasureExistsPred2
  rw [hfix] at this
  unfold IsTensorLiouvilleLtPred
  rw [e1, e2, ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact this

theorem abs_le_lem_1626 (y y' : h.W.M.F) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hy' : y'.integrable_integral_eq_of_tendsto_lem = 0) :
    |s.IsTensorLiouvilleLtPred y - s.IsTensorLiouvilleLtPred y'| ≤ dist y y' * s.mvpolyPolySuppDef := by
  unfold IsTensorLiouvilleLtPred
  rw [ArtinGaloisNs924.artin_galois_eq_lem_7346 hy, ArtinGaloisNs924.artin_galois_eq_lem_7346 hy']
  set a := (injDef_80 h.toExt).φ y
  set a' := (injDef_80 h.toExt).φ y'
  have hl := ((h.norm_iff_lem p).abs_eq_zero_lem_218 a a').2.2.2.2 s.IsConvexMeasureExistsPred2 Chain2.o s.artin_galois_mem_lem_414.1 (h.norm_iff_lem p).convex_measure_eq_zero_lem_570
  simp only [Place.convex_measure_eq_zero_lem_268, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (IsCombinatoricsGraphMemPred4 _ y) (IsCombinatoricsGraphMemPred4 _ y') = dist y y'
    exact (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.matrix_linear_eq_lem_3254 a'.matrix_linear_eq_lem_3254 ≤ dist y y' := by
    have e := FilteredRingGrading.convex_measure_le_lem_2794 (h.norm_iff_lem p).convex_measure_eq_lem_1214 a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.matrix_linear_eq_lem_3254) (y := a'.matrix_linear_eq_lem_3254), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.integrable_integral_eq_of_tendsto_lem - a'.integrable_integral_eq_of_tendsto_lem)]
  have hd : dist s.IsConvexMeasureExistsPred2 Chain2.o ≤ s.mvpolyPolySuppDef := s.sqrt_abs_le_lem_12
  calc _ ≤ dist a.matrix_linear_eq_lem_3254 a'.matrix_linear_eq_lem_3254 * dist s.IsConvexMeasureExistsPred2 Chain2.o := hl
    _ ≤ dist y y' * s.mvpolyPolySuppDef :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem mvpoly_poly_tot_deg_ne_zero_lem_6 : s.IsTensorLiouvilleLtPred 0 = 0 := by
  have e : (injDef_80 h.toExt).φ (0 : h.W.M.F) = 0 :=
    ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h.toExt) Unit A)
  have h0 : (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ 0) s.IsConvexMeasureExistsPred2 = 0 := by
    rw [e]
    exact core_arithmetic_eq_zero_lem_76 s.artin_galois_mem_lem_414.1
  exact (ArtinGaloisNs924.artin_galois_eq_lem_8286 (p := p) 0 s.IsConvexMeasureExistsPred2).trans h0

theorem matrix_linear_prop_lem_2210 (y : h.W.M.F) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : -(norm_integral_eq_of_measurable_lem (absDef_564 y) * s.mvpolyPolySuppDef) ≤ s.IsTensorLiouvilleLtPred y := by
  unfold IsTensorLiouvilleLtPred
  rw [ArtinGaloisNs924.artin_galois_eq_lem_7346 hy]
  exact s.artin_galois_le_lem_3690 hy

theorem artin_galois_exists_lem_540 (y : h.W.M.F) : s.IsTensorLiouvilleLtPred y = s.IsTensorLiouvilleLtPred y.matrix_linear_eq_lem_3254 := by
  unfold IsTensorLiouvilleLtPred
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 (h.norm_iff_lem p).convex_measure_eq_lem_1214]

theorem core_arithmetic_eq_of_matrix_zmod_lem : ∀ n' : s.core_arithmetic_eq_lem_17920.norm_iff_lem.T.toConvexMeasureNs1682.X, s.core_arithmetic_eq_lem_17920.norm_iff_lem.convex_measure_eq_lem_7024 n' = 0 →
    ∃ n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X, (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0 ∧
      ∀ y : h.W.M.F, (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y) n = s.IsTensorLiouvilleLtPred y + s.core_arithmetic_eq_lem_17920.norm_iff_lem.b y n' := by
  intro n' hn'
  refine ⟨mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 n', ArtinGaloisNs924.artin_galois_eq_zero_lem_862 s hn', fun y => ?_⟩
  have ho : s.IsTensorLiouvilleLtPred y = (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y) s.IsConvexMeasureExistsPred2 := ArtinGaloisNs924.artin_galois_eq_lem_8286 (p := p) y s.IsConvexMeasureExistsPred2
  rw [ArtinGaloisNs924.artin_galois_eq_lem_2986 s y hn', ho]
  ring

def prodDef_4 : ConvexMeasureIncNs h (injDef_80 h.toExt) p where
  core_arithmetic_eq_lem_17920 := s.core_arithmetic_eq_lem_17920
  R := s.abs_le_lem_580.choose
  res := s.abs_le_lem_580.choose_spec.choose
  polynomial_rings_eq_of_mvpoly_poly_lem_238 := s.arithmeticAction
  convex_measure_prop_lem_1384 := s.convex_measure_prop_lem_1384
  artin_galois_mem_of_matrix_lem_14 := s.artin_galois_mem_of_matrix_lem_14
  convexMeasureDef_382 := s.abs_le_lem_580.choose_spec.choose_spec.choose
  convex_measure_eq_zero_lem_36 := s.abs_le_lem_580.choose_spec.choose_spec.choose_spec
  line := s.poly_eq_lem_2
  len := s.mvpolyPolySuppDef
  artin_galois_le_lem_98 := s.artin_galois_le_lem_98
  off := s.IsTensorLiouvilleLtPred
  artin_galois_eq_lem_9852 := s.artin_galois_eq_lem_9852
  abs_le_lem_1626 := s.abs_le_lem_1626
  mvpoly_poly_tot_deg_ne_zero_lem_6 := s.mvpoly_poly_tot_deg_ne_zero_lem_6
  matrix_linear_prop_lem_2210 := s.matrix_linear_prop_lem_2210
  artin_galois_exists_lem_540 := s.artin_galois_exists_lem_540
  link := s.core_arithmetic_eq_of_matrix_zmod_lem

theorem artin_galois_eq_lem_1914 : s.prodDef_4.len = s.mvpolyPolySuppDef := rfl

theorem artin_galois_eq_lem_778 : s.prodDef_4.core_arithmetic_eq_lem_17920 = s.core_arithmetic_eq_lem_17920 := rfl

theorem artin_galois_eq_lem_2824 (z : h.W.M.F) :
    mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 (s.prodDef_4.nu_2 z) = convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ z) := by
  rw [convex_measure_eq_lem_730 s.artin_galois_mem_lem_414.2]
  exact congrArg (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2) (core_arithmetic_eq_lem_514 ((h.core_arithmetic_eq_lem_17920 p).core_arithmetic_prop_lem_1400 s.IsConvexMeasureExistsPred2.pt.1 s.artin_galois_mem_lem_414.2)
    (computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)) (combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h.toExt)) z)

theorem artin_galois_eq_lem_8352 (y : h.W.M.F) {m : s.prodDef_4.X} (hm : s.prodDef_4.convex_measure_eq_lem_7024 m = 0) :
    s.prodDef_4.b y m = (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ y) (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 m) := by
  exact ArtinGaloisNs924.artin_galois_eq_lem_2986 s y hm

end MatrixLinearStateNs

end ArtinDedekindLSeries.ArtinGaloisNs748
