module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCell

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
  lim : ∀ f (g : ℕ → X → K), ConvexMeasureCellNs f → (∀ n, ConvexMeasureCellNs (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace Closed2
variable {P : (X → K) → Prop} (h : Closed2 P) {E F : Set X}
include h

theorem mvpoly_poly_eq_lem_20 : P 0 := by simpa using h.smul 0 1 (ConvexMeasureCellNs.const 1) h.one

theorem convex_measure_eq_of_measurable_lem_2 (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := ConvexMeasureCellNs.convex_measure_prop_of_measurable_lem_4 (K := K) hE
  have := h.add _ _ (ConvexMeasureCellNs.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem convex_measure_eq_lem_2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (polynomial_rings_eq_lem_4284 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.convex_measure_prop_of_measurable_lem_4 hE) (.convex_measure_prop_of_measurable_lem_4 hF) pE polynomial_rings_eq_lem_4284

theorem convex_measure_prop_of_measurable_lem (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (polynomial_rings_eq_lem_4284 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.convex_measure_eq_of_measurable_lem_2 (hE.compl.inter hF.compl) (h.convex_measure_eq_lem_2 hE.compl hF.compl (h.convex_measure_eq_of_measurable_lem_2 hE pE) (h.convex_measure_eq_of_measurable_lem_2 hF polynomial_rings_eq_lem_4284))

theorem convex_measure_prop_of_measurable_lem_2 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.convex_measure_prop_of_measurable_lem_4 (.iUnion hE)) (fun n => .convex_measure_prop_of_measurable_lem_4 (measurable_exp_eq_of_cont_lem_2 n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.convex_measure_prop_of_measurable_lem (measurable_exp_eq_of_cont_lem_2 n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem convex_measure_prop_of_measurable_lem_4 {𝒢 : Set (Set X)} (gen : mvpolyPolyProdDef_8 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.mvpoly_poly_eq_lem_20
  | compl E hE ih => exact h.convex_measure_eq_of_measurable_lem_2 (measurable_exp_eq_of_cont_lem_2 hE) ih
  | iUnion E hE ih => exact h.convex_measure_prop_of_measurable_lem_2 (fun n => measurable_exp_eq_of_cont_lem_2 (hE n)) ih

theorem convex_measure_eq_of_measurable_lem (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : ConvexMeasureCellNs f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.mvpoly_poly_eq_lem_20
  | insert c s hc ih =>
    have simp := ConvexMeasureCellNs.convex_measure_prop_of_measurable_lem_4 (K := K) (hf.measurable_exp_eq_of_cont_lem_2 c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.measurable_exp_eq_of_cont_lem_2 c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : mvpolyPolyProdDef_8 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : ConvexMeasureCellNs f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.card_le_of_mvpoly_poly_lem_20.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.convex_measure_eq_of_measurable_lem (fun _ => h.convex_measure_prop_of_measurable_lem_4 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end Closed2

theorem Closed2.convex_measure_prop_lem_176 {P : (ℝ → K) → Prop} (h : Closed2 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : ConvexMeasureCellNs f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.convex_measure_eq_lem_2 measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.convex_measure_eq_of_measurable_lem_2 measurableSet_Ici (basic b hb))

theorem tendsto_eq_lem_106 {M : ConvexMeasureNs826.{0} K} (C : ConvexMeasureNs992 X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : ConvexMeasureCellNs f)
    (hg : ∀ n, ConvexMeasureCellNs (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (convexMeasureDef_516 C (g n) - convexMeasureDef_516 C f)) atTop (𝓝 0) := by
  have := C.fin
  have measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).measurable_exp_eq_of_cont_lem_2 True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν measurable_exp_eq_of_cont_lem_2
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [abs_ne_lem_70 (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
