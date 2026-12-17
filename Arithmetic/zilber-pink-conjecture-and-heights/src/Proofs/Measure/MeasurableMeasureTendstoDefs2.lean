module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs2

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs1048
variable {K : Type} [Field K] {X : Type} [aux_sym_1718 : MeasurableSpace X]

structure aux_sym_223 (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, AuxNs3632 f → AuxNs3632 g → P f → P g → P (f + g)
  mul : ∀ f g, AuxNs3632 f → AuxNs3632 g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, AuxNs3632 f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), AuxNs3632 f → (∀ n, AuxNs3632 (g n)) → (∀ n, P (g n)) →
    (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace aux_sym_223
variable {P : (X → K) → Prop} (h : aux_sym_223 P) {E F : Set X}
include h

theorem aux_sym_256 : P 0 := by
  simpa using h.smul 0 1 (.const 1) h.one

theorem aux_sym_292 (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have hs := AuxNs3632.aux_decl_155 (K := K) hE
  convert h.add 1 _ (.const 1) (hs.map ((-1 : K) • ·)) h.one (h.smul _ _ hs pE) using 1
  simp [Set.indicator_compl, sub_eq_add_neg]; rfl

theorem aux_lem_4 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (aux_sym_6514 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.aux_decl_155 hE) (.aux_decl_155 hF) pE aux_sym_6514

theorem aux_lem_9 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (aux_sym_6514 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  simpa [← Set.compl_union] using
    h.aux_sym_292 (hE.compl.inter hF.compl) (h.aux_lem_4 hE.compl hF.compl (h.aux_sym_292 hE pE) (h.aux_sym_292 hF aux_sym_6514))

theorem aux_lem_22 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have key n : MeasurableSet (Set.accumulate E n) ∧ P ((Set.accumulate E n).indicator 1) := by
    induction n with
    | zero => simpa [Set.accumulate_zero_nat] using ⟨hE 0, pE 0⟩
    | succ n ih => simpa using ⟨ih.1.union (hE _), h.aux_lem_9 ih.1 (hE _) ih.2 (pE _)⟩
  refine h.lim _ _ (.aux_decl_155 (.iUnion hE)) (fun n => .aux_decl_155 (key n).1) (fun n => (key n).2)
    fun x => ?_
  by_cases hx : x ∈ ⋃ n, E n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [hx, Set.mem_accumulate.2 ⟨k, hn, hk⟩]
  · exact .of_forall fun n => by simp_all

theorem aux_decl_155 {𝒢 : Set (Set X)} (gen : aux_sym_1718 = .generateFrom 𝒢)
    (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) :=
  MeasurableSpace.generateFrom_induction (p := fun t _ => P (t.indicator 1)) 𝒢
    (fun t ht _ => basic t ht) (by simp; exact h.aux_sym_256) (fun t ht => h.aux_sym_292 (gen.ge _ ht))
    (fun s hs => h.aux_lem_22 fun n => gen.ge _ (hs n)) E (gen.le _ hE)

theorem aux_lem_200 (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : AuxNs3632 f)
    (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact h.aux_sym_256
  | insert c s hc ih =>
    have hE := hf.aux_sym_8596 c
    convert h.add _ _ ((AuxNs3632.aux_decl_155 hE).map (c • ·)) (hf.map _)
      (h.smul c _ (.aux_decl_155 hE) (ind _ hE)) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : aux_sym_1718 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    {f : X → K} (hf : AuxNs3632 f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.aux_sym_4293.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => ((Finset.range n).image c : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.aux_lem_200 (fun _ => h.aux_decl_155 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ (Set.mem_range_self x)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩)) _
end aux_sym_223

theorem aux_sym_223.of_indicator_lem {P : (ℝ → K) → Prop} (h : aux_sym_223 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : AuxNs3632 f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.aux_lem_4 measurableSet_Ici measurableSet_Ici.compl (basic a ha)
    (h.aux_sym_292 measurableSet_Ici (basic b hb))

theorem tendsto_nhds_of_eventually_lem_6 {M : aux_sym_3844.{0} K} (C : AuxNs3234 X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K}
    (hf : AuxNs3632 f)
    (hg : ∀ n, AuxNs3632 (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => aux_sym_3844.aux_sym_332 (auxDef_8324 C (g n) - auxDef_8324 C f)) atTop (𝓝 0) := by
  simp only [aux_ne_lem_233 (hg _) hf, measureReal_def]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν
    (fun n => ((hg n).map₂ hf (· ≠ ·)).aux_sym_8596 True) fun x => (lim x).mono fun n hn => by simp [hn]
  simpa [Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using this)

end aux_sym_4249.AuxNs4096.AuxNs1048
