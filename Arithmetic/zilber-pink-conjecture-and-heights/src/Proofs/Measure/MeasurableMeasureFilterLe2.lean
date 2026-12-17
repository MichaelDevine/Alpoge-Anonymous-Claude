module

public import Proofs.Measure.MeasurableMeasureFilterEq8

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

private theorem aux_le_lem_1950 {U : Set ℝ} (aux_sym_8036 : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases aux_sym_2099 : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := aux_sym_2099
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at aux_sym_2099
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (aux_sym_8036.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := aux_sym_2099 b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem i_sup_eq_lem_14 {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (h_step_26664 : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (h_step_26664 b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem i_sup_i_union_eq_of_measurable_lem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : aux_sym_6440 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | aux_sym_8036
  · simp [aux_sym_7861.val_bot]
  obtain ⟨a, ha, haU, h_step_26664⟩ := aux_le_lem_1950 aux_sym_8036
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from i_sup_eq_lem_14 hs haU h_step_26664,
    i_sup_eq_lem_14 z.anti haU h_step_26664, aux_sym_7861.i_sup_eq_lem_11 hmono.directed_le]
  exact i_sup_i_union_eq_lem_2 (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem i_union_eq_lem_6 {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem i_sup_eq_lem_76 (x y : aux_sym_6440 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (aux_decl_825 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have aux_sym_10077 : ∀ a, (aux_decl_825 x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← i_sup_i_union_eq_of_measurable_lem (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (aux_eq_lem_1601 x y a) hV.ordConnected,
      ← prod_iUnion₂, i_union_eq_lem_6 hV]
  rw [inf_comm, ← i_sup_i_union_eq_of_measurable_lem (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [aux_sym_10077, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, i_union_eq_lem_6 hU]

theorem aux_eq_lem_11156 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x y : aux_sym_6440 L) :
    aux_decl_825 (comp φ hφ x) (comp ψ hψ y) = (aux_decl_825 x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, aux_sym_9987, aux_sym_9987]
  exact i_sup_eq_lem_76 x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem aux_eq_lem_8437 (x : aux_sym_6440 L) : aux_decl_825 x x = x.aux_decl_3.map fun a => (a, a) := by
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, aux_eq_lem_3850]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem i_sup_eq_lem_22 (x : aux_sym_6440 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem aux_lem_25241 (t : ℝ≥0) : AuxNs1460 fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem eq_of_nnreal_lem_535 (t : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_226 t x = comp _ (aux_lem_25241 t) x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_9987]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [aux_lem_33349, aux_sym_7735, ha, x.top]
  · have h_step_10179 : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [h_step_10179, i_sup_eq_lem_22, eq_of_nnreal_lem_444 ht]

theorem eq_of_nnreal_lem_490 (s t : ℝ≥0) (x y : aux_sym_6440 L) :
    aux_decl_825 (aux_sym_226 s x) (aux_sym_226 t y) = (aux_decl_825 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [eq_of_nnreal_lem_535, eq_of_nnreal_lem_535, aux_eq_lem_11156]

theorem aux_lem_14963 : AuxNs1460 id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem aux_eq_lem_174 (x : aux_sym_6440 L) : comp id aux_lem_14963 x = x :=
  aux_sym_6440.ext (funext fun a => by rw [aux_sym_9987]; exact i_sup_eq_lem_22 x a)

theorem indicator_lem_9 {U : Set ℝ} (hU : IsUpperSet U) : AuxNs1460 (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem i_sup_eq_lem_4 (x : aux_sym_6440 L) {U : Set ℝ} (hU : IsUpperSet U) :
    aux_sym_294 (⨆ b ∈ U, x.step b) = comp _ (indicator_lem_9 hU) x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_4019, aux_sym_9987]
  have h_step_10179 : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at h_step_10179 ⊢ <;> simp [h_step_10179, x.top]

end aux_sym_4249.aux_sym_6440.AuxNs4192
