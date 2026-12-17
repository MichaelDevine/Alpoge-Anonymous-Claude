module

public import Proofs.Measure.MeasurableMeasureFilterEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

theorem i_sup_i_union_eq_of_measurable_lem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : aux_sym_6440 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [aux_sym_7861.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', aux_sym_7861.i_sup_eq_lem_11 anti.directed_le]
  exact i_sup_i_union_eq_lem_2 (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem i_union_eq_lem_6 {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem i_sup_eq_lem_76 (x y : aux_sym_6440 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (aux_decl_825 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (aux_decl_825 x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← i_sup_i_union_eq_of_measurable_lem (μ := aux_decl_825 x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [aux_eq_lem_1601, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, i_union_eq_lem_6 hU]
  rw [← i_sup_i_union_eq_of_measurable_lem y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, i_union_eq_lem_6 hV]

theorem aux_eq_lem_11156 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x y : aux_sym_6440 L) :
    aux_decl_825 (comp φ hφ x) (comp ψ hψ y) = (aux_decl_825 x y).map fun p => (φ p.1, ψ p.2) :=
  eq_of_measure_lem_10 _ _ fun a b => by
    have aux_sym_8596 : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply aux_sym_8596 (measurableSet_Ici.prod measurableSet_Ici), aux_sym_9987, aux_sym_9987,
      ← i_sup_eq_lem_76 x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem aux_eq_lem_8437 (x : aux_sym_6440 L) : aux_decl_825 x x = x.aux_decl_3.map fun a => (a, a) :=
  eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← aux_eq_lem_3850,
      ← Ici_inter_Ici]
    rfl

theorem i_sup_eq_lem_22 (x : aux_sym_6440 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem aux_lem_25241 (t : ℝ≥0) : AuxNs1460 fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  aux_sym_1741 := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem eq_of_nnreal_lem_535 (t : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_226 t x = comp _ (aux_lem_25241 t) x := by
  ext a
  rw [aux_sym_9987]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_lem_33349, ite_eq_left rfl, aux_sym_7735]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [eq_of_nnreal_lem_444 ht, ← i_sup_eq_lem_22]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem eq_of_nnreal_lem_490 (s t : ℝ≥0) (x y : aux_sym_6440 L) :
    aux_decl_825 (aux_sym_226 s x) (aux_sym_226 t y) = (aux_decl_825 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [eq_of_nnreal_lem_535, eq_of_nnreal_lem_535, aux_eq_lem_11156]

theorem aux_lem_14963 : AuxNs1460 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem aux_eq_lem_174 (x : aux_sym_6440 L) : comp id aux_lem_14963 x = x := aux_sym_6440.ext (funext fun a => i_sup_eq_lem_22 x a)

theorem indicator_lem_9 {U : Set ℝ} (hU : IsUpperSet U) : AuxNs1460 (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  aux_sym_1741 := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem i_sup_eq_lem_4 (x : aux_sym_6440 L) {U : Set ℝ} (hU : IsUpperSet U) :
    aux_sym_294 (⨆ b ∈ U, x.step b) = comp _ (indicator_lem_9 hU) x := by
  ext a
  rw [aux_sym_9987]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [aux_eq_lem_13615 _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [aux_eq_lem_7326 _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [aux_eq_lem_12890 _ h₁, none]

end aux_sym_4249.aux_sym_6440.AuxNs4192
