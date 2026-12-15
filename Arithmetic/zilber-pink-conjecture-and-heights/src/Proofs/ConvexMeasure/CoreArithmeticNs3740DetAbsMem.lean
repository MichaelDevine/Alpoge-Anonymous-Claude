import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
set_option autoImplicit false

noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric

section h_step_hyp_23048
variable (D : PolynomialRingsNs280)

theorem det_abs_mem_lem_4 {g : CoreArithmeticNs1920 D.n ℝ} (hg : g ∈ CoreArithmeticNs4008 D) : IsUnit g.det := by
  have h : g ∈ {g : CoreArithmeticNs1920 D.n ℝ | CoreArithmeticNs1730 D g} := connectedComponentIn_subset {g : CoreArithmeticNs1920 D.n ℝ | CoreArithmeticNs1730 D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem convex_measure_mem_lem_404 : (1 : CoreArithmeticNs1920 D.n ℝ) ∈ CoreArithmeticNs4008 D := by
  apply mem_connectedComponentIn
  show CoreArithmeticNs1730 D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev ClosedStruct6 : Type := {g : CoreArithmeticNs1920 D.n ℝ // g ∈ CoreArithmeticNs4008 D}

variable [hG : Fact IsPolynomialRingsIffPred]
include hG

theorem closed_mem_lem_6 : IsClosed (CoreArithmeticNs4008 D) := (hG.out D).1

theorem convex_measure_mem_lem_106 {g : CoreArithmeticNs1920 D.n ℝ} (hg : g ∈ CoreArithmeticNs4008 D) : g⁻¹ ∈ CoreArithmeticNs4008 D := ((hG.out D).2.2.1 g hg).2.1

theorem convex_measure_mem_lem_236 {g h : CoreArithmeticNs1920 D.n ℝ} (hg : g ∈ CoreArithmeticNs4008 D) (hh : h ∈ CoreArithmeticNs4008 D) : g * h ∈ CoreArithmeticNs4008 D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance h_step_hyp_28812 : Group (ClosedStruct6 D) where
  mul a b := ⟨a.1 * b.1, convex_measure_mem_lem_236 D a.2 b.2⟩
  one := ⟨1, convex_measure_mem_lem_404 D⟩
  inv a := ⟨a.1⁻¹, convex_measure_mem_lem_106 D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (det_abs_mem_lem_4 D a.2))

instance h_step_hyp_36688 : IsTopologicalGroup (ClosedStruct6 D) where
  continuous_mul := by
    show Continuous fun p : ClosedStruct6 D × ClosedStruct6 D => (⟨p.1.1 * p.2.1, convex_measure_mem_lem_236 D p.1.2 p.2.2⟩ : ClosedStruct6 D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : ClosedStruct6 D => (⟨a.1⁻¹, convex_measure_mem_lem_106 D a.2⟩ : ClosedStruct6 D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : ClosedStruct6 D, a.1.det ≠ 0 := fun a => (det_abs_mem_lem_4 D a.2).ne_zero
    have he : (fun a : ClosedStruct6 D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance h_step_hyp_11944 : LocallyCompactSpace (ClosedStruct6 D) := by
  haveI : LocallyCompactSpace (CoreArithmeticNs1920 D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (closed_mem_lem_6 D).locallyCompactSpace

theorem measurable_exists_lem_10 : ∃ ν, IsAbsEqZeroPred D ν := by
  letI : MeasurableSpace (ClosedStruct6 D) := borel _
  haveI : BorelSpace (ClosedStruct6 D) := ⟨rfl⟩
  let μ : Measure (ClosedStruct6 D) := Measure.haar
  let f : ClosedStruct6 D → CoreArithmeticNs2252 D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_diff_hyp_96 : Continuous fun g : CoreArithmeticNs2252 D.n => derivDef_10 D D.y₀ (of g *ᵥ D.y₀) := by
    have core_arithmetic_eq_lem_15176 : Continuous fun g : CoreArithmeticNs2252 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact core_arithmetic_eq_lem_15176.dotProduct (continuous_const.matrix_mulVec core_arithmetic_eq_lem_15176)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((CoreArithmeticNs4008 D)ᶜ : Set (CoreArithmeticNs2252 D.n)) := (closed_mem_lem_6 D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ fun g : CoreArithmeticNs2252 D.n => (h * of g : CoreArithmeticNs1920 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := CoreArithmeticNs2252 D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : ClosedStruct6 D => (⟨h, hh⟩ : ClosedStruct6 D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : ClosedStruct6 D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : CoreArithmeticNs2252 D.n | derivDef_10 D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le h_diff_hyp_96 continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : ClosedStruct6 D | derivDef_10 D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (h_diff_hyp_96.comp hfc) continuous_const
      have h1 : (1 : ClosedStruct6 D) ∈ {a : ClosedStruct6 D | derivDef_10 D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show derivDef_10 D D.y₀ ((1 : CoreArithmeticNs1920 D.n ℝ) *ᵥ D.y₀) < r
        simpa [derivDef_10, euclid_norm_eq_lem_8] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : derivDef_10 D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show derivDef_10 D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (closed_mem_lem_6 D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : CoreArithmeticNs2252 D.n | derivDef_10 D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ CoreArithmeticNs4008 D | derivDef_10 D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end h_step_hyp_23048

theorem convex_measure_eq_lem_810 : SubmoduleStruct32 := by
  intro hG D
  haveI : Fact IsPolynomialRingsIffPred := ⟨hG⟩
  exact measurable_exists_lem_10 D

end PureShimura.CoreArithmeticNs3740
