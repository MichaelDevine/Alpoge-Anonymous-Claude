module
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasurePrimeEventuallyEq4
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6610
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem aux_sym_2097 (hW : auxDef_5356) {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : aux_sym_9676 U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [aux_sym_9676, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem of_measurable_lem_11 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {j : ℕ}
    (hj : j ≤ n) : AuxNs5949 n (auxDef_5939 j (aux_sym_9676 U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact aux_sym_2097 hW hUI μ
    · exact zero_le
  · unfold auxDef_5939; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold auxDef_5939; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem of_measurable_lem_49 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (ha : AuxNs5949 n a) (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    AuxNs5949 n (fun i μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) := by
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [auxDef_5939]
    by_cases hμ : μ ∈ U
    · have hg : aux_sym_9676 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have aux_sym_6739 : i = m := by omega
          subst aux_sym_6739
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (h_step_13206 μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : aux_sym_9676 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem of_measurable_lem_23 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hc : AuxNs5949 n c) (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    AuxNs5949 n (fun i μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ) := by
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [auxDef_5939]
    by_cases hμ : μ ∈ U
    · have hg : aux_sym_9676 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have aux_sym_6739 : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [aux_sym_6739] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (h_step_13206 μ hμ))
          rw [aux_sym_6739]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : aux_sym_9676 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem eq_of_nnreal_lem_553 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (t : ℝ≥0) : aux_sym_9833.aux_sym_23 p (t • aux_sym_9676 U) = t • aux_sym_9676 U := by
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, aux_sym_9676, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem eq_of_nnreal_lem_247 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (t t' : ℝ≥0) :
    aux_decl_804 p (aux_sym_9833.aux_sym_23 p (t • aux_sym_9676 U)) (aux_sym_9833.aux_sym_23 p (t' • aux_sym_9676 U)) = ((t : ℝ) - t') ^ 2 * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  rw [eq_of_nnreal_lem_553 hUI, eq_of_nnreal_lem_553 hUI]
  unfold aux_decl_804 integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem eq_of_nnreal_lem_104 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    aux_sym_6029 p n (nnrealDef_63 U m ε) (auxDef_5939 (m + 1) (aux_sym_9676 U)) = (ε : ℝ) ^ 2 * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  unfold aux_sym_6029
  rw [Finset.sum_eq_single m]
  · have h1 : nnrealDef_63 U m ε m = (1 - ε) • aux_sym_9676 U := by simp [nnrealDef_63]
    have h2 : auxDef_5939 (m + 1) (aux_sym_9676 U) m = (1 : ℝ≥0) •  aux_sym_9676 U := by simp [auxDef_5939]
    rw [h1, h2, eq_of_nnreal_lem_247 hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : nnrealDef_63 U m ε i = auxDef_5939 (m + 1) (aux_sym_9676 U) i := by
      simp only [nnrealDef_63, auxDef_5939]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold aux_decl_804
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem eq_of_nnreal_lem_540 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    aux_sym_6029 p n (nnrealDef_76 U m ε) (auxDef_5939 m (aux_sym_9676 U)) = (ε : ℝ) ^ 2 * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  unfold aux_sym_6029
  rw [Finset.sum_eq_single m]
  · have h1 : nnrealDef_76 U m ε m = ε • aux_sym_9676 U := by simp [nnrealDef_76]
    have h2 : auxDef_5939 m (aux_sym_9676 U) m = (0 : ℝ≥0) •  aux_sym_9676 U := by simp [auxDef_5939]
    rw [h1, h2, eq_of_nnreal_lem_247 hUI]
    push_cast
    ring
  · intro i _ hi
    have h : nnrealDef_76 U m ε i = auxDef_5939 m (aux_sym_9676 U) i := by
      simp only [nnrealDef_76, auxDef_5939]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold aux_decl_804
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem of_measurable_nnreal_lem_31 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : AuxNs5949 n (nnrealDef_63 U m ε) := by
  have hg : Measurable (aux_sym_9676 U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * aux_sym_9676 U μ ≤ aux_sym_9676 U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold nnrealDef_63; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold nnrealDef_63; split_ifs
    · exact aux_sym_2097 hW hUI μ
    · exact (hle μ).trans (aux_sym_2097 hW hUI μ)
    · exact zero_le
  · unfold nnrealDef_63
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold nnrealDef_63; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem of_measurable_nnreal_lem_12 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : AuxNs5949 n (nnrealDef_76 U m ε) := by
  have hg : Measurable (aux_sym_9676 U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * aux_sym_9676 U μ ≤ aux_sym_9676 U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold nnrealDef_76; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold nnrealDef_76; split_ifs
    · exact aux_sym_2097 hW hUI μ
    · exact (hle μ).trans (aux_sym_2097 hW hUI μ)
    · exact zero_le
  · unfold nnrealDef_76
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold nnrealDef_76; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem of_measurable_nnreal_lem_24 (hW : auxDef_5356) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    aux_sym_5666 p (aux_sym_9833.aux_sym_23 p f) := by
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator h_step_41930, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem eq_of_nnreal_lem_273 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : integralPrimeNnrealDef p f (t • g) = t * integralPrimeNnrealDef p f g := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem eq_zero_of_nnreal_lem_33 (f : ℝ → ℝ≥0) : integralPrimeNnrealDef p f 0 = 0 := by
  unfold integralPrimeNnrealDef; simp

omit [W.IsDense] in
theorem aux_eq_zero_lem_511 : aux_sym_9833.aux_sym_23 p 0 = 0 := by
  funext μ; simp [aux_sym_9833.aux_sym_23]

omit [W.IsDense] in
theorem eq_of_nnreal_lem_391 (f g : ℝ → ℝ≥0) : integralPrimeNnrealDef p f g = integralPrimeNnrealDef p g f := by
  unfold integralPrimeNnrealDef; congr 1; funext μ; ring

omit [W.IsDense] in
theorem lt_of_measurable_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((fun μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) + fun μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ))
            (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) +
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((fun μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) ⊓ fun μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ))
        (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i - auxDef_5939 m (aux_sym_9676 U) i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 m (aux_sym_9676 U) i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i)) -
        (if i < m then 2 * θ * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) else 0) := by
  classical
  have hcg : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by simpa using eq_of_nnreal_lem_553 hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → aux_sym_9676 U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → aux_sym_9676 U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have h_step_13534 : aux_sym_5666 p (aux_sym_9676 U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact aux_sym_2097 hW hUI μ⟩⟩
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : auxDef_5939 m (aux_sym_9676 U) i = aux_sym_9676 U := by simp [auxDef_5939, h]
    have hb : auxDef_5939 (m + 1) (aux_sym_9676 U) i = aux_sym_9676 U := by simp [auxDef_5939, show i < m + 1 by omega]
    rw [he, hb, tsub_self, aux_eq_zero_lem_511, eq_zero_of_nnreal_lem_33,             add_zero, if_pos h, hcg]
    rw [eq_of_nnreal_lem_391 _ (aux_sym_9676 U), eq_of_nnreal_lem_391 _ (aux_sym_9676 U),    eq_of_nnreal_lem_391 _ (aux_sym_9676 U)]
    have hsum : aux_sym_9833.aux_sym_23 p (a i) + aux_sym_9833.aux_sym_23 p (c i) =
        aux_sym_9833.aux_sym_23 p ((fun μ => a i μ - θ * aux_sym_9676 U μ) + fun μ => c i μ - θ * aux_sym_9676 U μ) + (2 * θ) • aux_sym_9676 U := by
      funext μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        have h1 : θ * aux_sym_9676 U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (h_step_13206 μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * aux_sym_9676 U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (h_step_13206 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := of_measurable_nnreal_lem_24 hW (ha.1 i) (h_step_37978 i)
    have hcc : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (c i)) := of_measurable_nnreal_lem_24 hW (hc.1 i) (hBc i)
    have hX : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p ((fun μ => a i μ - θ * aux_sym_9676 U μ) + fun μ => c i μ - θ * aux_sym_9676 U μ)) :=
      of_measurable_nnreal_lem_24 hW (((ha.1 i).sub (measurable_const.mul    h_step_13534.1)).add ((hc.1 i).sub (measurable_const.mul h_step_13534.1)))
        (B := aux_sym_7615 + aux_sym_7990) fun μ => add_le_add (tsub_le_self.trans (h_step_37978 i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := eq_of_nnreal_lem_165 hca hcc h_step_13534
    rw [hsum, eq_of_nnreal_lem_165 hX (h_step_13534.smul _) h_step_13534, eq_of_nnreal_lem_273] at e1
    push_cast at e1
    linarith
  · subst h
    have he : auxDef_5939 i (aux_sym_9676 U) i = 0 := by simp [auxDef_5939]
    have hb : auxDef_5939 (i + 1) (aux_sym_9676 U) i = aux_sym_9676 U := by simp [auxDef_5939]
    rw [he, hb, tsub_zero, aux_eq_zero_lem_511, eq_zero_of_nnreal_lem_33, eq_zero_of_nnreal_lem_33, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (h_step_13206 μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  · have he : auxDef_5939 m (aux_sym_9676 U) i = 0 := by simp [auxDef_5939, show ¬ i < m by omega]
    have hb : auxDef_5939 (m + 1) (aux_sym_9676 U) i = 0 := by simp [auxDef_5939, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [aux_eq_zero_lem_511, eq_zero_of_nnreal_lem_33]

end aux_sym_9833.Cone.AuxNs6610
