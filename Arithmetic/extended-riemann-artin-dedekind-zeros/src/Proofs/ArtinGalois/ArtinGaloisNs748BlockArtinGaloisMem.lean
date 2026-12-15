module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.ArtinGaloisNs748Abs84
public import Proofs.CoreArithmetic.ArtinGaloisNs748ClosedCoreArithmeticLe
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmetic1458
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs748CombinatoricsGraph552
public import Proofs.ArtinGalois.ArtinGaloisNs2330ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs562ArtinGaloisNe
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.FieldIntegrableLe2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLePart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

namespace ArtinGaloisBlockNs

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓}

theorem artin_galois_mem_lem_734 : (Chain2.o : B.T.toConvexMeasureNs1682.X) ∈ absDef_468 B := by
  have h_finrank_le_hyp_98 : B.T.o.pow Unit ∈ B.T.L Unit := B.T.matrix_mem_lem_52 Unit
  have h_step_hyp_12022 : B.T.o ∈ B.T.C Unit := by
    have := B.T.prop_fld_1106 Unit h_finrank_le_hyp_98
    rwa [Closed2.matrix_mem_lem_262] at this
  refine ⟨B.norm_iff_lem.convex_measure_eq_zero_lem_570, h_finrank_le_hyp_98, 0, ?_⟩
  show B.T.tensorPower 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.tensorPower (-0) B.T.o
  rw [neg_zero, Closed2.convex_measure_mem_lem_46 h_step_hyp_12022, Closed2.matrix_mem_lem_262]
  exact ⟨le_rfl, le_rfl⟩

theorem convex_measure_le_lem_572 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) {z : M.F} (hz : IsCoreArithmeticExistsPred342 z) :
    convex_measure_eq_lem_4730 B n z ∈ absDef_468 B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [convex_measure_eq_zero_lem_142 hn.2]; exact hn.1, convex_measure_prop_lem_268 hn.2 ha⟩

theorem artin_galois_mem_lem_906 {IsSchemesCurvesNeZeroPred10 : List M.F} (hb : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCoreArithmeticExistsPred342 z) {n : B.T.toConvexMeasureNs1682.X}
    (hn : n ∈ absDef_468 B) : IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 B) n ∈ absDef_468 B := by
  induction IsSchemesCurvesNeZeroPred10 generalizing n with
  | nil => exact hn
  | cons z IsSchemesCurvesNeZeroPred10 ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (convex_measure_le_lem_572 hn (hb z List.mem_cons_self))

theorem artin_galois_le_lem_1330 {IsSchemesCurvesNeZeroPred10 : List M.F} (hc : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCardLePred12 z) (hb : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCoreArithmeticExistsPred342 z)
    {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) :
    dist (IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 B) n) Chain2.o ≤ dist n Chain2.o + (IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum := by
  induction IsSchemesCurvesNeZeroPred10 generalizing n with
  | nil => simp
  | cons z IsSchemesCurvesNeZeroPred10 ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (convex_measure_le_lem_572 hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (convex_measure_eq_lem_4730 B n z) n Chain2.o
    have h3 := core_arithmetic_eq_lem_13170 hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem artin_galois_le_lem_1094 {IsSchemesCurvesNeZeroPred10 : List M.F} (hc : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCardLePred12 z) (hb : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCoreArithmeticExistsPred342 z)
    {y : M.F} (hy : IsCardLePred12 y) (c : ℝ) (hip : ∀ z ∈ IsSchemesCurvesNeZeroPred10, -(c * norm_integral_eq_of_measurable_lem z) ≤ tensorLiouvilleDef_126 y z)
    {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) :
    B.norm_iff_lem.b y n - c * (IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum ≤ B.norm_iff_lem.b y (IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 B) n) := by
  induction IsSchemesCurvesNeZeroPred10 generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z IsSchemesCurvesNeZeroPred10 ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (convex_measure_le_lem_572 hn (hb z List.mem_cons_self))
    have h2 := core_arithmetic_le_lem_5424 hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.norm_iff_lem.b y (List.foldl (convex_measure_eq_lem_4730 B) n (z :: IsSchemesCurvesNeZeroPred10)) =
        B.norm_iff_lem.b y (List.foldl (convex_measure_eq_lem_4730 B) (convex_measure_eq_lem_4730 B n z) IsSchemesCurvesNeZeroPred10) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem artin_galois_le_lem_2516 {IsSchemesCurvesNeZeroPred10 : List M.F} (hc : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCardLePred12 z) (hb : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCoreArithmeticExistsPred342 z)
    {y : M.F} (hy : IsCardLePred12 y) (c : ℝ) (hip : ∀ z ∈ IsSchemesCurvesNeZeroPred10, -(c * norm_integral_eq_of_measurable_lem z) ≤ tensorLiouvilleDef_126 y z) :
    -(c * (IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum) ≤ B.norm_iff_lem.b y (IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 B) Chain2.o) :=
  calc -(c * (IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum) = B.norm_iff_lem.b y Chain2.o - c * (IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum := by
        rw [B.norm_iff_lem.convex_measure_eq_zero_lem_268]; ring
    _ ≤ _ := artin_galois_le_lem_1094 hc hb hy c hip artin_galois_mem_lem_734

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsAbsEqPred26 (h : ConvexMeasureReductionNs L) : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) h.W.M := ⟨h.W.act, h.W.prop_fld_1460⟩

theorem artin_galois_eq_lem_3672 {h : ConvexMeasureReductionNs L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {z : h.W.M.F} (hz : ∃ I : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 I ∧ ConvexMeasureConeNs26 I z) :
    (IsAbsEqPred26 h).convexMeasureDef_370 (IsCoreArithmeticEqPred10 g) z = z := by
  obtain ⟨I, hI, h_step_hyp_23722⟩ := hz
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
  have h_eq_hyp_9790 : Renaming (IsCoreArithmeticEqPred10 g).1 (J.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) := combinatorics_graph_prop_lem_524 matrix_eq_zero_lem_168
  have hd : Disjoint I (J.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact h_step_hyp_23722 (IsCoreArithmeticEqPred10 g) _ h_eq_hyp_9790 hd

theorem artin_galois_eq_lem_8818 {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {IsSchemesCurvesNeZeroPred10 : List h.W.M.F}
    (hz : ∀ z ∈ IsSchemesCurvesNeZeroPred10, (IsAbsEqPred26 h).convexMeasureDef_370 g z = z) {n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X} (hn : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n = n) :
    (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g (IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) n) = IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) n := by
  induction IsSchemesCurvesNeZeroPred10 generalizing n with
  | nil => exact hn
  | cons z IsSchemesCurvesNeZeroPred10 ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [core_arithmetic_eq_lem_19570 (h.core_arithmetic_eq_lem_17920 p) (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) (IsAbsEqPred26 h) (h.convex_measure_prop_lem_1384 p), hn, hz z List.mem_cons_self]

theorem artin_galois_exists_lem_664 (h : Ext L) (y : h.W.M.F) : ((injDef_80 h).φ y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := by
  show (IsCombinatoricsGraphMemPred4 (artin_galois_eq_lem_2234 h) y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem
  simp only [IsCombinatoricsGraphMemPred4, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, ConvexMeasureNs826.convex_measure_eq_lem_1608]

theorem artin_galois_eq_zero_lem_686 (h : Ext L) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) {z : h.W.M.F}
    (hz : ∃ J : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 J ∧ ConvexMeasureConeNs26 J z) : tensorLiouvilleDef_126 ((injDef_80 h).φ (h.W.F x)) z = 0 := by
  haveI := h.artin_galois_eq_lem_1964
  obtain ⟨J, matrix_eq_zero_lem_168, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have h_step_hyp_23722 : ConvexMeasureConeNs26 I (h.W.F x) := disjoint_exists_lem_46 (W := h.W) hI
  obtain ⟨g, hg⟩ := combinatorics_graph_eq_lem_5772 (artin_galois_eq_lem_2234 h) I
  have heq : (injDef_80 h).φ (h.W.F x) = g • h.W.F x := hg _ h_step_hyp_23722
  have hN : ConvexMeasureConeNs14 ((injDef_80 h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, h.W.convex_measure_eq_lem_6266]
    exact convex_measure_eq_lem_858 (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact matrix_eq_zero_lem_168 _ hn' m rfl
  exact convex_measure_eq_zero_of_disjoint_lem_2 (W := h.W) hd hN (combinatorics_graph_prop_lem_268 (artin_galois_eq_lem_2234 h) h_step_hyp_23722) hzJ

end Host

end ArtinGaloisBlockNs

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure MatrixLinearStateNs (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) where
  IsSchemesCurvesNeZeroPred10 : List h.W.M.F
  convexMeasureDef_242 : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCardLePred12 z
  bdd : ∀ z ∈ IsSchemesCurvesNeZeroPred10, IsCoreArithmeticExistsPred342 z
  log_eventually_lem_8 : ∀ z ∈ IsSchemesCurvesNeZeroPred10, ∃ I : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 I ∧ ConvexMeasureConeNs26 I z

namespace MatrixLinearStateNs

variable {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} (s : MatrixLinearStateNs h p)

def IsConvexMeasureExistsPred2 : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X := s.IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) Chain2.o

def mvpolyPolySuppDef : ℝ := (s.IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum

theorem artin_galois_le_lem_98 : 0 ≤ s.mvpolyPolySuppDef :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem artin_galois_mem_lem_414 : s.IsConvexMeasureExistsPred2 ∈ absDef_468 (h.core_arithmetic_eq_lem_17920 p) :=
  ArtinGaloisBlockNs.artin_galois_mem_lem_906 s.bdd ArtinGaloisBlockNs.artin_galois_mem_lem_734

theorem polynomial_rings_exists_lem (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app (IsCoreArithmeticEqPred10 g) s.IsConvexMeasureExistsPred2.pt.1 = s.IsConvexMeasureExistsPred2.pt.1 :=
  congrArg (fun n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X => n.pt.1)
    (ArtinGaloisBlockNs.artin_galois_eq_lem_8818 (IsCoreArithmeticEqPred10 g) (fun z hz => ArtinGaloisBlockNs.artin_galois_eq_lem_3672 g (s.log_eventually_lem_8 z hz)) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_6376 (IsCoreArithmeticEqPred10 g)))

theorem sqrt_abs_le_lem_12 : dist s.IsConvexMeasureExistsPred2 Chain2.o ≤ s.mvpolyPolySuppDef := by
  have := ArtinGaloisBlockNs.artin_galois_le_lem_1330 s.convexMeasureDef_242 s.bdd (ArtinGaloisBlockNs.artin_galois_mem_lem_734 (B := h.core_arithmetic_eq_lem_17920 p))
  rw [dist_self, zero_add] at this
  exact this

theorem artin_galois_le_lem_3690 {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) :
    -(norm_integral_eq_of_measurable_lem (absDef_564 y) * s.mvpolyPolySuppDef) ≤ (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ y) s.IsConvexMeasureExistsPred2 := by
  have hc : IsCardLePred12 ((injDef_80 h.toExt).φ y) := (ArtinGaloisBlockNs.artin_galois_exists_lem_664 h.toExt y).trans hy
  exact ArtinGaloisBlockNs.artin_galois_le_lem_2516 s.convexMeasureDef_242 s.bdd hc (norm_integral_eq_of_measurable_lem (absDef_564 y)) fun z hz => by
    obtain ⟨J, matrix_eq_zero_lem_168, hzJ⟩ := s.log_eventually_lem_8 z hz
    exact ArtinGaloisNs2330.artin_galois_le_lem_2046 h.toExt hy (s.convexMeasureDef_242 z hz) matrix_eq_zero_lem_168 hzJ

theorem artin_galois_le_lem_2278 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (h.W.F x) (h.W.F x')) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) (hn : (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0) :
    (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ (h.W.F x)) n + (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.artin_galois_eq_lem_1964
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := combinatorics_graph_eq_lem_5772 (artin_galois_eq_lem_2234 h.toExt) (I ∪ I')
  have e1 : (injDef_80 h.toExt).φ (h.W.F x) = h.W.matrix_linear_eq_lem_120 g (h.W.F x) :=
    hg _ ((disjoint_exists_lem_46 (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (injDef_80 h.toExt).φ (h.W.F x') = h.W.matrix_linear_eq_lem_120 g (h.W.F x') :=
    hg _ ((disjoint_exists_lem_46 (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.norm_iff_lem p).convex_measure_eq_lem_7024 ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_7024 g⁻¹ n'.pt.2
  have k := ArtinGaloisNs562.artin_galois_le_lem_2402 h p ⟨I, hI⟩ ⟨I', hI'⟩ h_eq_hyp_3362 _ hvol
  have e : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g⁻¹ n') = n' := by
    rw [← (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_5586, mul_inv_cancel, (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_6906]
  have linear_recurrence_eq_lem_486 := h.core_arithmetic_eq_lem_3396 p g (h.W.F x) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g⁻¹ n')
  have linear_recurrence_eq_lem_500 := h.core_arithmetic_eq_lem_3396 p g (h.W.F x') ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g⁻¹ n')
  rw [e] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rw [e1, e2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  exact k

theorem artin_galois_le_lem_2852 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (h.W.F x) (h.W.F x')) :
    0 ≤ (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ (h.W.F x)) s.IsConvexMeasureExistsPred2 +
      (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ (h.W.F x')) s.IsConvexMeasureExistsPred2 := by
  have key : ∀ {u : ConvexMeasureNs406 CombinatoricsGraphNs16}, u.CombinatoricsGraphNs34 → 0 ≤ (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ (h.W.F u)) s.IsConvexMeasureExistsPred2 := by
    intro u hu
    have hc : IsCardLePred12 ((injDef_80 h.toExt).φ (h.W.F u)) :=
      (ArtinGaloisBlockNs.artin_galois_exists_lem_664 h.toExt _).trans (h.W.convex_measure_eq_zero_lem_364 hu).1
    have := ArtinGaloisBlockNs.artin_galois_le_lem_2516 (B := h.core_arithmetic_eq_lem_17920 p) s.convexMeasureDef_242 s.bdd hc 0
      (fun z hz => by rw [ArtinGaloisBlockNs.artin_galois_eq_zero_lem_686 h.toExt hu (s.log_eventually_lem_8 z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end MatrixLinearStateNs

end ArtinDedekindLSeries.ArtinGaloisNs748
