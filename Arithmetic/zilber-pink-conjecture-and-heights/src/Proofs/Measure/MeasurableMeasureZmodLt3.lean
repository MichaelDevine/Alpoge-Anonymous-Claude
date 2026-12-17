module
public import Proofs.Measure.MeasurableMeasureZmodEq15
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Topology.TendstoNhdsFilter34
public import Proofs.Measure.MeasureFilterDistLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5862
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem lt_of_nnreal_lem_3 (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • auxDef_5939 j (aux_sym_9676 U)) i μ = if i < j then t * aux_sym_9676 U μ else 0 := by
  unfold auxDef_5939
  by_cases h : i < j <;> simp [h]

theorem measurable_of_nnreal_lem_14 {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • auxDef_5939 j (aux_sym_9676 U)) i) := by
  have hg : Measurable (aux_sym_9676 U) := measurable_real_toNNReal.indicator hU
  unfold auxDef_5939
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem of_nnreal_lem_9 {a f : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hf : ∀ i, Measurable (f i))
    (h_step_31253 : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : AuxNs5949 n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, h_step_31253, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem of_measurable_lem_48 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    AuxNs5949 n (a - min ω 1 • auxDef_5939 (m + 1) (aux_sym_9676 U)) ∧ AuxNs5949 n (c - min ω 1 • auxDef_5939 m (aux_sym_9676 U)) ∧
      (∀ i, ∀ μ ∈ aux_decl_165 p, (c - min ω 1 • auxDef_5939 m (aux_sym_9676 U)) i μ ≤ (a - min ω 1 • auxDef_5939 (m + 1) (aux_sym_9676 U)) i μ) ∧
      min ω 1 • auxDef_5939 (m + 1) (aux_sym_9676 U) + (a - min ω 1 • auxDef_5939 (m + 1) (aux_sym_9676 U)) = a ∧
      min ω 1 • auxDef_5939 m (aux_sym_9676 U) + (c - min ω 1 • auxDef_5939 m (aux_sym_9676 U)) = c := by
  set θ := min ω 1 with hθ
  have h_step_32720 : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have aux_sym_2022 : ∀ μ, μ ∉ U → aux_sym_9676 U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * aux_sym_9676 U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * aux_sym_9676 U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, aux_sym_9676, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right h_step_32720 zero_le
    calc c m μ + θ * aux_sym_9676 U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have h_step_2607 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * aux_sym_9676 U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have h_step_5732 : ∀ i, ∀ μ ∈ U, i < m → θ * aux_sym_9676 U μ ≤ c i μ := fun i μ hμ hi =>
    (h_step_2607 (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine of_nnreal_lem_9 ha (fun i => measurable_of_nnreal_lem_14 hU _ _ i)
      (fun i μ => ?_)
    rw [lt_of_nnreal_lem_3, lt_of_nnreal_lem_3]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [aux_sym_2022 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine of_nnreal_lem_9 hc (fun i => measurable_of_nnreal_lem_14 hU _ _ i)
      (fun i μ => ?_)
    rw [lt_of_nnreal_lem_3, lt_of_nnreal_lem_3]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [aux_sym_2022 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ h_step_41930
    simp only [Pi.sub_apply]
    rw [lt_of_nnreal_lem_3, lt_of_nnreal_lem_3]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ h_step_41930).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ h_step_41930).1
    · rw [aux_sym_2022 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ h_step_41930).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [lt_of_nnreal_lem_3]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_step_2607 i μ hμ (by omega)
      · rw [aux_sym_2022 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [lt_of_nnreal_lem_3]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_step_5732 i μ hμ hi
      · rw [aux_sym_2022 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem measurable_lem_4 : MeasurableSet (aux_decl_165 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (aux_lem_31020 (p := p)).1.1

theorem eq_of_nnreal_lem_391 (f g : ℝ → ℝ≥0) : integralPrimeNnrealDef p f g = integralPrimeNnrealDef p g f := by
  unfold integralPrimeNnrealDef
  congr 1
  funext μ
  ring

theorem eq_of_nnreal_lem_42 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : integralPrimeNnrealDef p f (t • g) = t * integralPrimeNnrealDef p f g := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem of_nnreal_lem_117 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    aux_sym_5666 p (aux_sym_9833.aux_sym_23 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator measurable_lem_4, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, hB μ]
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

theorem of_measurable_lem_52 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) : aux_sym_5666 p (aux_sym_9676 U) := by
  obtain ⟨hm, hb⟩ := AuxNs4630.measurable_nnreal_le_lem_2 hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem sum_mem_of_nnreal_finset_lem {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, aux_sym_5666 p (f i)) :
    aux_sym_5666 p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact aux_sym_5666.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem sum_eq_of_nnreal_finset_lem_16 {ι : Type} {δ : ℝ → ℝ≥0} (hδ : aux_sym_5666 p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, aux_sym_5666 p (f i)) : integralPrimeNnrealDef p δ (∑ i ∈ s, f i) = ∑ i ∈ s, integralPrimeNnrealDef p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integralPrimeNnrealDef]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, eq_of_nnreal_lem_165 (hf j) (sum_mem_of_nnreal_finset_lem s hf) hδ, ih]

theorem of_measurable_nnreal_lem_28 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : AuxNs5949 n (t • auxDef_5939 j (aux_sym_9676 U)) := by
  refine AuxNs4630.of_measurable_nnreal_lem_11 hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold auxDef_5939
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem finset_sum_eq_of_nnreal_lem {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • aux_sym_9676 U) :
    aux_decl_156 p n f g = ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9676 U) + x₁ * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f m)) (aux_sym_9676 U) := by
  unfold aux_decl_156
  have hP : ∀ i, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9833.aux_sym_23 p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9676 U) := by
    intro i
    rw [hg i, AuxNs4630.eq_of_nnreal_lem_120, AuxNs4630.aux_eq_lem_9078 hUI, eq_of_nnreal_lem_42]
  have hsplit : ∀ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9833.aux_sym_23 p (g i)) =
      (if i < m then integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9676 U) else 0) +
        (if i = m then x₁ * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f i)) (aux_sym_9676 U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem eq_of_measurable_nnreal_lem {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • aux_sym_9676 U + f') :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9676 U) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f') (aux_sym_9676 U) + t * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have hc : aux_sym_9833.aux_sym_23 p f = t • aux_sym_9676 U + aux_sym_9833.aux_sym_23 p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, aux_sym_9676, hμU]
  have hγ := of_measurable_lem_52 hU hUI
  have hγ' : aux_sym_5666 p (t • aux_sym_9676 U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, eq_of_nnreal_lem_391, eq_of_nnreal_lem_165 hγ' (of_nnreal_lem_117 hf' hb) hγ, eq_of_nnreal_lem_42, eq_of_nnreal_lem_391 (aux_sym_9676 U) (aux_sym_9833.aux_sym_23 p f')]
  ring

theorem of_zmod_nnreal_lem_35 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_34 E (zmodPrimeNnrealDef_6 S n a E) := by
  have h := (aux_eq_lem_12799 S ha le_rfl hE).1
  have hr : aux_sym_27 p n ∘ E = E := by
    funext ω
    simp [aux_sym_27]
  rwa [hr] at h

theorem of_zmod_nnreal_lem_47 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (v : OnePoint (ZMod p)) : AuxNs3846 (zmodNnrealDef_14 S n a c E₁ E₂ v) ∧ aux_sym_34 (aux_sym_352 E₁ E₂) (zmodNnrealDef_14 S n a c E₁ E₂ v) := by
  have hl := (aux_lem_14401 (p := p) hE v).1
  refine ⟨AuxNs148.aux_lem_26905 (aux_sym_460 S ha) (aux_sym_460 S hc) hl,
    AuxNs5947.aux_sym_459 ((of_zmod_nnreal_lem_35 S ha hl.aux_decl_90).mono ?_) ((of_zmod_nnreal_lem_35 S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    cases v with
    | infty => simp [aux_sym_4010, h.2]
    | coe s => simp [aux_sym_4010, h.1, h.2]
  · intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    cases v with
    | infty => simp [aux_sym_8286, h.1]
    | coe s => simp [aux_sym_8286, h.2]

theorem eq_of_zmod_nnreal_lem_33 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (t : ℝ≥0)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n (t • a) (t • c) E₁ E₂ v = t • zmodNnrealDef_14 S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := aux_lem_14401 (p := p) hE v
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [aux_lem_17964 S ha t hL.aux_decl_90, aux_lem_17964 S hc t hL.snd, aux_sym_10020.aux_sym_7451]

end aux_sym_9833.AuxNs5862
