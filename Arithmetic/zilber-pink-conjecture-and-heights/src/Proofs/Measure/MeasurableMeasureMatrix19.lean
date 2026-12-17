import Mathlib
import Proofs.Measure.MeasurableMeasureIntegrable162
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Metric

section h_step_20413
variable (D : AuxStruct54)

theorem det_lem_31 {g : aux_sym_5046 D.n ℝ} (hg : g ∈ aux_sym_11009 D) : IsUnit g.det := by
  have h : g ∈ {g : aux_sym_5046 D.n ℝ | aux_sym_4497 D g} := connectedComponentIn_subset {g : aux_sym_5046 D.n ℝ | aux_sym_4497 D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem aux_mem_lem_2068 : (1 : aux_sym_5046 D.n ℝ) ∈ aux_sym_11009 D := by
  apply mem_connectedComponentIn
  show aux_sym_4497 D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev auxDef_10724 : Type := {g : aux_sym_5046 D.n ℝ // g ∈ aux_sym_11009 D}

variable [hG : Fact auxDef_144]
include hG

theorem aux_lem_13262 : IsClosed (aux_sym_11009 D) := (hG.out D).1

theorem aux_mem_lem_511 {g : aux_sym_5046 D.n ℝ} (hg : g ∈ aux_sym_11009 D) : g⁻¹ ∈ aux_sym_11009 D := ((hG.out D).2.2.1 g hg).2.1

theorem aux_mem_lem_1142 {g h : aux_sym_5046 D.n ℝ} (hg : g ∈ aux_sym_11009 D) (hh : h ∈ aux_sym_11009 D) : g * h ∈ aux_sym_11009 D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance h_step_25454 : Group (auxDef_10724 D) where
  mul a b := ⟨a.1 * b.1, aux_mem_lem_1142 D a.2 b.2⟩
  one := ⟨1, aux_mem_lem_2068 D⟩
  inv a := ⟨a.1⁻¹, aux_mem_lem_511 D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (det_lem_31 D a.2))

instance h_step_32382 : IsTopologicalGroup (auxDef_10724 D) where
  continuous_mul := by
    show Continuous fun p : auxDef_10724 D × auxDef_10724 D => (⟨p.1.1 * p.2.1, aux_mem_lem_1142 D p.1.2 p.2.2⟩ : auxDef_10724 D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : auxDef_10724 D => (⟨a.1⁻¹, aux_mem_lem_511 D a.2⟩ : auxDef_10724 D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : auxDef_10724 D, a.1.det ≠ 0 := fun a => (det_lem_31 D a.2).ne_zero
    have he : (fun a : auxDef_10724 D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance h_step_10527 : LocallyCompactSpace (auxDef_10724 D) := by
  haveI : LocallyCompactSpace (aux_sym_5046 D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (aux_lem_13262 D).locallyCompactSpace

theorem aux_exists_lem_361 : ∃ ν, measureDef D ν := by
  letI : MeasurableSpace (auxDef_10724 D) := borel _
  haveI : BorelSpace (auxDef_10724 D) := ⟨rfl⟩
  let μ : Measure (auxDef_10724 D) := Measure.haar
  let f : auxDef_10724 D → aux_sym_6047 D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_step_49406 : Continuous fun g : aux_sym_6047 D.n => aux_decl_452 D D.y₀ (of g *ᵥ D.y₀) := by
    have aux_sym_6589 : Continuous fun g : aux_sym_6047 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact aux_sym_6589.dotProduct (continuous_const.matrix_mulVec aux_sym_6589)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((aux_sym_11009 D)ᶜ : Set (aux_sym_6047 D.n)) := (aux_lem_13262 D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ fun g : aux_sym_6047 D.n => (h * of g : aux_sym_5046 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := aux_sym_6047 D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : auxDef_10724 D => (⟨h, hh⟩ : auxDef_10724 D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : auxDef_10724 D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : aux_sym_6047 D.n | aux_decl_452 D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le h_step_49406 continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : auxDef_10724 D | aux_decl_452 D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (h_step_49406.comp hfc) continuous_const
      have h1 : (1 : auxDef_10724 D) ∈ {a : auxDef_10724 D | aux_decl_452 D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show aux_decl_452 D D.y₀ ((1 : aux_sym_5046 D.n ℝ) *ᵥ D.y₀) < r
        simpa [aux_decl_452, aux_sym_8639] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : aux_decl_452 D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show aux_decl_452 D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (aux_lem_13262 D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : aux_sym_6047 D.n | aux_decl_452 D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ aux_sym_11009 D | aux_decl_452 D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end h_step_20413

theorem aux_lem_3438 : auxDef_4686 := by
  intro hG D
  haveI : Fact auxDef_144 := ⟨hG⟩
  exact aux_exists_lem_361 D

end aux_sym_6671.aux_sym_10278
