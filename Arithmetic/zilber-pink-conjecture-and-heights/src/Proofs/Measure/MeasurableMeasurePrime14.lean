module
public import Proofs.Measure.MeasurableMeasureZmodLe23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527.MeasurableMeasureNs73
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355
open aux_sym_9833.Cone.AuxNs6610

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def aux_sym_6712 (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - auxDef_5939 n (fun _ : ℝ => r) i μ

theorem of_nnreal_lem_123 (n : ℕ) (r : ℝ≥0) : AuxNs5949 n (auxDef_5939 n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold auxDef_5939; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold auxDef_5939; rw [if_neg (by omega)]

theorem eq_of_nnreal_lem_105 {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : auxDef_5939 n (fun _ : ℝ => r) i μ = r := by
  simp only [auxDef_5939, if_pos hi]

theorem of_nnreal_lem_325 (ha : AuxNs5949 n a) (r : ℝ≥0) : AuxNs5949 n (aux_sym_6712 n r a) := by
  have hβ := of_nnreal_lem_123 n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold aux_sym_6712
    by_cases h : i + 1 < n
    · rw [eq_of_nnreal_lem_105 h, eq_of_nnreal_lem_105 (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [aux_sym_6712, ha.2.2.2 i hi]

theorem eq_of_nnreal_lem_239 (ha : AuxNs5949 n a) {r : ℝ≥0} (hra : ∀ μ ∈ aux_decl_165 p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ aux_decl_165 p, a i μ = (auxDef_5939 n (fun _ : ℝ => r) + aux_sym_6712 n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = auxDef_5939 n (fun _ : ℝ => r) i μ + (a i μ - auxDef_5939 n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [eq_of_nnreal_lem_105 h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [auxDef_5939, if_neg h, Pi.zero_apply]
    exact zero_le

theorem of_measurable_lem_29 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) :
    aux_sym_5666 p (aux_sym_9676 U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact aux_sym_2097 hW hUI μ⟩⟩

theorem of_measurable_nnreal_lem_22 (hW : auxDef_5356) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f + g)) γ = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) γ + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) γ := by
  have h : aux_sym_9833.aux_sym_23 p (f + g) = aux_sym_9833.aux_sym_23 p f + aux_sym_9833.aux_sym_23 p g := by
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  rw [h, eq_of_nnreal_lem_391 (aux_sym_9833.aux_sym_23 p f + aux_sym_9833.aux_sym_23 p g) γ, eq_of_nnreal_lem_165 (of_measurable_nnreal_lem_24 hW hf hfB) (of_measurable_nnreal_lem_24 hW hg hgB) hγ,
    eq_of_nnreal_lem_391 γ (aux_sym_9833.aux_sym_23 p f), eq_of_nnreal_lem_391 γ (aux_sym_9833.aux_sym_23 p g)]

theorem eq_of_measurable_lem_16 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (ha : AuxNs5949 n a)
    (hc : AuxNs5949 n c) (m i : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a + c) i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) +
            (if i = m then integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9676 U) else 0) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) +
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i)) := by
  have hγ := of_measurable_lem_29 hW hU hUI
  have hcg : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by simpa using eq_of_nnreal_lem_553 hUI (1 : ℝ≥0)
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show auxDef_5939 m (aux_sym_9676 U) i = aux_sym_9676 U by simp [auxDef_5939, h],
      show auxDef_5939 (m + 1) (aux_sym_9676 U) i = aux_sym_9676 U by simp [auxDef_5939, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact of_measurable_nnreal_lem_22 hW (ha.1 i) (hc.1 i) (h_step_37978 i) (hBc i) hγ
  · subst h
    rw [show auxDef_5939 i (aux_sym_9676 U) i = 0 by simp [auxDef_5939], show auxDef_5939 (i + 1) (aux_sym_9676 U) i = aux_sym_9676 U by simp [auxDef_5939],
      if_pos rfl, hcg, aux_eq_zero_lem_511]
    simp only [eq_zero_of_nnreal_lem_33, zero_add]
  · rw [show auxDef_5939 m (aux_sym_9676 U) i = 0 by simp [auxDef_5939, show ¬ i < m by omega],
      show auxDef_5939 (m + 1) (aux_sym_9676 U) i = 0 by simp [auxDef_5939, show ¬ i < m + 1 by omega], if_neg h.ne', aux_eq_zero_lem_511]
    simp only [eq_zero_of_nnreal_lem_33, add_zero]

theorem of_measurable_lem_46 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p)
    (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {m : ℕ} (hm : m < n) :
    aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9676 U) =
      aux_decl_156 p n a (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c (auxDef_5939 (m + 1) (aux_sym_9676 U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => eq_of_measurable_lem_16 hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold aux_decl_156
  exact h

theorem lt_of_measurable_nnreal_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (ha : AuxNs5949 n a)
    (hc : AuxNs5949 n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ aux_decl_165 p, r ≤ a (n - 1) μ)
    (h_step_36781 : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a + c) i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) +
            (if i = m then integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9676 U) else 0) =
      (if i < m then integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun _ : ℝ => r)) (aux_sym_9676 U) else 0) +
        (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((aux_sym_6712 n r a + c) i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) +
          integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_6712 n r a i ⊓ c i))
            (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i - auxDef_5939 m (aux_sym_9676 U) i))) := by
  have hγ := of_measurable_lem_29 hW hU hUI
  have hcg : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by simpa using eq_of_nnreal_lem_553 hUI (1 : ℝ≥0)
  have ha' := of_nnreal_lem_325 ha r
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha'.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have aux_sym_7472 : i < n := by omega
    rw [show auxDef_5939 m (aux_sym_9676 U) i = aux_sym_9676 U by simp [auxDef_5939, h],
      show auxDef_5939 (m + 1) (aux_sym_9676 U) i = aux_sym_9676 U by simp [auxDef_5939, show i < m + 1 by omega], tsub_self, aux_eq_zero_lem_511,
      if_neg h.ne, if_pos h]
    simp only [eq_zero_of_nnreal_lem_33,         hcg, add_zero]
    have hsum : aux_sym_9833.aux_sym_23 p ((a + c) i) = aux_sym_9833.aux_sym_23 p ((fun _ : ℝ => r) + (aux_sym_6712 n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [eq_of_nnreal_lem_239             ha hra i μ hμ]
        simp only [Pi.add_apply, eq_of_nnreal_lem_105 aux_sym_7472, add_assoc]
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact of_measurable_nnreal_lem_22 hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := aux_sym_7615 + aux_sym_7990)
      (fun μ => add_le_add (h_step_37978 i μ) (hBc i μ)) hγ
  · subst h
    rw [show auxDef_5939 i (aux_sym_9676 U) i = 0 by simp [auxDef_5939], show auxDef_5939 (i + 1) (aux_sym_9676 U) i = aux_sym_9676 U by simp [auxDef_5939],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, aux_eq_zero_lem_511]
    simp only [eq_zero_of_nnreal_lem_33, zero_add]
    unfold integralPrimeNnrealDef
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ aux_sym_6712 n r a i μ := by
        unfold aux_sym_6712
        rw [eq_of_nnreal_lem_105 hm]
        exact le_tsub_of_add_le_right (h_step_36781 μ hμU)
      simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [aux_sym_9676, Set.indicator_of_notMem hμU]
  · rw [show auxDef_5939 m (aux_sym_9676 U) i = 0 by simp [auxDef_5939, show ¬ i < m by omega],
      show auxDef_5939 (m + 1) (aux_sym_9676 U) i = 0 by simp [auxDef_5939, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, aux_eq_zero_lem_511]
    simp only [eq_zero_of_nnreal_lem_33, add_zero]

theorem finset_sum_mem_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p)
    (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ aux_decl_165 p, r ≤ a (n - 1) μ)
    (h_step_36781 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9676 U) =
      m * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun _ : ℝ => r)) (aux_sym_9676 U) +
        (aux_decl_156 p n (aux_sym_6712 n r a + c) (auxDef_5939 m (aux_sym_9676 U)) +
          ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_6712 n r a i ⊓ c i))
            (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i - auxDef_5939 m (aux_sym_9676 U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => lt_of_measurable_nnreal_lem_2 hW hU hUI ha hc hm hra h_step_36781 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun _ : ℝ => r)) (aux_sym_9676 U) else 0) =
      m * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun _ : ℝ => r)) (aux_sym_9676 U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold aux_decl_156
  exact h

end aux_sym_9833.Cone.AuxNs2527.MeasurableMeasureNs73
