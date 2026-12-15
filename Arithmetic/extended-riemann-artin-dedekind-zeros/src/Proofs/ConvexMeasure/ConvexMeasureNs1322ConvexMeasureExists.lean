module

public import Proofs.ConvexMeasure.ConvexMeasureNs1322LimitsConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_exists_lem_102 {U : Set ℝ} (coeff_ne_zero_of_val_lem : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases artin_galois_exists_of_submodule_matrix_lem : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := artin_galois_exists_of_submodule_matrix_lem
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (coeff_ne_zero_of_val_lem.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := artin_galois_exists_of_submodule_matrix_lem b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem convex_measure_mem_lem_116 {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (h_eq_hyp_4600 : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (h_eq_hyp_4600 b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem convex_measure_mem_of_measurable_lem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : FilteredRingGrading L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · simp [CoreArithmeticExtendNs4.val_bot]
  obtain ⟨a, ha, haU, h_eq_hyp_4600⟩ := convex_measure_exists_lem_102 coeff_ne_zero_of_val_lem
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from convex_measure_mem_lem_116 hs haU h_eq_hyp_4600,
    convex_measure_mem_lem_116 z.anti haU h_eq_hyp_4600, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 hmono.directed_le]
  exact convex_measure_eq_of_mono_lem_32 (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem convex_measure_mem_lem_196 {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem convex_measure_mem_lem_492 (x y : FilteredRingGrading L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (complex_analytic_eq_lem_698 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have artin_galois_le_lem_3434 : ∀ a, (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← convex_measure_mem_of_measurable_lem (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (tendsto_eq_lem_66 x y a) hV.ordConnected,
      ← prod_iUnion₂, convex_measure_mem_lem_196 hV]
  rw [inf_comm, ← convex_measure_mem_of_measurable_lem (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [artin_galois_le_lem_3434, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, convex_measure_mem_lem_196 hU]

theorem convex_measure_eq_lem_5052 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (comp φ hφ x) (comp ψ hψ y) = (complex_analytic_eq_lem_698 x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, abs_le_lem_2240, abs_le_lem_2240]
  exact convex_measure_mem_lem_492 x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem convex_measure_mem_lem_276 (x : FilteredRingGrading L) : complex_analytic_eq_lem_698 x x = x.schemes_curves_eq_lem_2.map fun a => (a, a) := by
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, convex_measure_eq_lem_1800]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem convex_measure_mem_lem_166 (x : FilteredRingGrading L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem convex_measure_eq_lem_5734 (t : ℝ≥0) : ConvexMeasureNs412 fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem abs_lt_lem_544 (t : ℝ≥0) (x : FilteredRingGrading L) : tensorLiouvilleDef_6 t x = comp _ (convex_measure_eq_lem_5734 t) x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [abs_le_lem_2240]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [convex_measure_eq_zero_lem_1130, convex_measure_le_lem_3048, ha, x.top]
  · have h_closed_hyp_32 : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [h_closed_hyp_32, convex_measure_mem_lem_166, convex_measure_le_lem_3558 ht]

theorem convex_measure_eq_lem_6924 (s t : ℝ≥0) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (tensorLiouvilleDef_6 s x) (tensorLiouvilleDef_6 t y) = (complex_analytic_eq_lem_698 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [abs_lt_lem_544, abs_lt_lem_544, convex_measure_eq_lem_5052]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem convex_measure_eq_lem_92 (x : FilteredRingGrading L) : comp id convex_measure_eq_lem_3378 x = x :=
  FilteredRingGrading.ext (funext fun a => by rw [abs_le_lem_2240]; exact convex_measure_mem_lem_166 x a)

theorem convex_measure_prop_lem_1618 {U : Set ℝ} (hU : IsUpperSet U) : ConvexMeasureNs412 (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem convex_measure_mem_lem_60 (x : FilteredRingGrading L) {U : Set ℝ} (hU : IsUpperSet U) :
    propIndicator (⨆ b ∈ U, x.step b) = comp _ (convex_measure_prop_lem_1618 hU) x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_le_lem_1502, abs_le_lem_2240]
  have h_closed_hyp_32 : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at h_closed_hyp_32 ⊢ <;> simp [h_closed_hyp_32, x.top]

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
