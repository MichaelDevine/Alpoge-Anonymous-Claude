module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
variable {K : Type} [Field K] {X : Type} [mvpolyPolyProdDef_8 : MeasurableSpace X]

structure Closed2 (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, ConvexMeasureCellNs f → ConvexMeasureCellNs g → P f → P g → P (f + g)
  mul : ∀ f g, ConvexMeasureCellNs f → ConvexMeasureCellNs g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, ConvexMeasureCellNs f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), ConvexMeasureCellNs f → (∀ n, ConvexMeasureCellNs (g n)) → (∀ n, P (g n)) →
    (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace Closed2
variable {P : (X → K) → Prop} (h : Closed2 P) {E F : Set X}
include h

theorem mvpoly_poly_eq_lem_20 : P 0 := by
  simpa using h.smul 0 1 (.const 1) h.one

theorem convex_measure_eq_of_measurable_lem_2 (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have hs := ConvexMeasureCellNs.convex_measure_prop_of_measurable_lem_4 (K := K) hE
  convert h.add 1 _ (.const 1) (hs.map ((-1 : K) • ·)) h.one (h.smul _ _ hs pE) using 1
  simp [Set.indicator_compl, sub_eq_add_neg]; rfl

theorem convex_measure_eq_lem_2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (polynomial_rings_eq_lem_4284 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.convex_measure_prop_of_measurable_lem_4 hE) (.convex_measure_prop_of_measurable_lem_4 hF) pE polynomial_rings_eq_lem_4284

theorem convex_measure_prop_of_measurable_lem (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (polynomial_rings_eq_lem_4284 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  simpa [← Set.compl_union] using
    h.convex_measure_eq_of_measurable_lem_2 (hE.compl.inter hF.compl) (h.convex_measure_eq_lem_2 hE.compl hF.compl (h.convex_measure_eq_of_measurable_lem_2 hE pE) (h.convex_measure_eq_of_measurable_lem_2 hF polynomial_rings_eq_lem_4284))

theorem convex_measure_prop_of_measurable_lem_2 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have key n : MeasurableSet (Set.accumulate E n) ∧ P ((Set.accumulate E n).indicator 1) := by
    induction n with
    | zero => simpa [Set.accumulate_zero_nat] using ⟨hE 0, pE 0⟩
    | succ n ih => simpa using ⟨ih.1.union (hE _), h.convex_measure_prop_of_measurable_lem ih.1 (hE _) ih.2 (pE _)⟩
  refine h.lim _ _ (.convex_measure_prop_of_measurable_lem_4 (.iUnion hE)) (fun n => .convex_measure_prop_of_measurable_lem_4 (key n).1) (fun n => (key n).2)
    fun x => ?_
  by_cases hx : x ∈ ⋃ n, E n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [hx, Set.mem_accumulate.2 ⟨k, hn, hk⟩]
  · exact .of_forall fun n => by simp_all

theorem convex_measure_prop_of_measurable_lem_4 {𝒢 : Set (Set X)} (gen : mvpolyPolyProdDef_8 = .generateFrom 𝒢)
    (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) :=
  MeasurableSpace.generateFrom_induction (p := fun t _ => P (t.indicator 1)) 𝒢
    (fun t ht _ => basic t ht) (by simp; exact h.mvpoly_poly_eq_lem_20) (fun t ht => h.convex_measure_eq_of_measurable_lem_2 (gen.ge _ ht))
    (fun s hs => h.convex_measure_prop_of_measurable_lem_2 fun n => gen.ge _ (hs n)) E (gen.le _ hE)

theorem convex_measure_eq_of_measurable_lem (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : ConvexMeasureCellNs f)
    (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact h.mvpoly_poly_eq_lem_20
  | insert c s hc ih =>
    have hE := hf.measurable_exp_eq_of_cont_lem_2 c
    convert h.add _ _ ((ConvexMeasureCellNs.convex_measure_prop_of_measurable_lem_4 hE).map (c • ·)) (hf.map _)
      (h.smul c _ (.convex_measure_prop_of_measurable_lem_4 hE) (ind _ hE)) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : mvpolyPolyProdDef_8 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    {f : X → K} (hf : ConvexMeasureCellNs f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.card_le_of_mvpoly_poly_lem_20.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => ((Finset.range n).image c : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.convex_measure_eq_of_measurable_lem (fun _ => h.convex_measure_prop_of_measurable_lem_4 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ (Set.mem_range_self x)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩)) _
end Closed2

theorem Closed2.convex_measure_prop_lem_176 {P : (ℝ → K) → Prop} (h : Closed2 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : ConvexMeasureCellNs f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.convex_measure_eq_lem_2 measurableSet_Ici measurableSet_Ici.compl (basic a ha)
    (h.convex_measure_eq_of_measurable_lem_2 measurableSet_Ici (basic b hb))

theorem tendsto_eq_lem_106 {M : ConvexMeasureNs826.{0} K} (C : ConvexMeasureNs992 X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K}
    (hf : ConvexMeasureCellNs f)
    (hg : ∀ n, ConvexMeasureCellNs (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (convexMeasureDef_516 C (g n) - convexMeasureDef_516 C f)) atTop (𝓝 0) := by
  simp only [abs_ne_lem_70 (hg _) hf, measureReal_def]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν
    (fun n => ((hg n).map₂ hf (· ≠ ·)).measurable_exp_eq_of_cont_lem_2 True) fun x => (lim x).mono fun n hn => by simp [hn]
  simpa [Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using this)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
