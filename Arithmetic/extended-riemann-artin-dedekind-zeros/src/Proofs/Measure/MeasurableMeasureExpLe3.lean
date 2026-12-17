module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasurePrimeExpDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasurableMeasureNs82

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem aux_le_lem_5434 (sc : AuxStruct286) : sc.lo ≤ sc.Y := by
  have aux_sym_8036 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := sc.ω.aux_sym_7409
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := aux_sym_8036
  exact (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2

theorem log_lt_of_exp_lem {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {i : ℕ}
    (hμ : μ ∈ Set.Ioc (h * Real.exp (i * η)) (h * Real.exp ((i + 1) * η))) :
    0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = (i : ℤ) := by
  obtain ⟨h1, h2⟩ := hμ
  have h_step_40290 : 0 < μ := lt_trans (by positivity) h1
  refine ⟨h_step_40290, ?_⟩
  have hq : 0 < μ / h := div_pos h_step_40290 hh
  have l1 : (i : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
    linarith [mul_comm h (Real.exp (i * η))]
  have aux_sym_1247 : Real.log (μ / h) ≤ ((i : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
    linarith [mul_comm h (Real.exp ((i + 1) * η))]
  have a1 : (i : ℝ) < Real.log (μ / h) / η := by rw [lt_div_iff₀ hη]; exact l1
  have a2 : Real.log (μ / h) / η ≤ (i : ℝ) + 1 := by rw [div_le_iff₀ hη]; exact aux_sym_1247
  have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem exp_log_mem_lem {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ)
    (hk : 0 ≤ ⌈Real.log (μ / h) / η⌉ - 1) :
    μ ∈ Set.Ioc (h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) * η))
      (h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) + 1) * η)) := by
  have hc : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℝ) = ((⌈Real.log (μ / h) / η⌉ : ℤ) : ℝ) - 1 := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℤ) = ⌈Real.log (μ / h) / η⌉ - 1 :=
      Int.toNat_of_nonneg hk
    exact_mod_cast h1
  rw [hc]
  have c1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have c2 := Int.le_ceil (Real.log (μ / h) / η)
  have hq : 0 < μ / h := div_pos hμ hh
  have l1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
    have h3 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) < Real.log (μ / h) / η := by linarith
    rwa [lt_div_iff₀ hη] at h3
  have aux_sym_1247 : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
    have h3 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) := by linarith
    rwa [div_le_iff₀ hη] at h3
  constructor
  · have h4 := (Real.lt_log_iff_exp_lt hq).1 l1
    rw [lt_div_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η))]
  · have h4 := (Real.log_le_iff_le_exp hq).1 aux_sym_1247
    rw [div_le_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η))]

theorem finset_mem_lem_8 {h η : ℝ} {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : aux_sym_6503) (h_step_17464 : g.β = h) (h_step_27380 : g.η = η) {j : ℕ} {μ : ℝ} (aux_sym_8036 : P.aux_sym_3831 h η j μ ≠ 0) :
    ∃ i ∈ Finset.Ico 0 (0 + k₁.toNat), μ ∈ g.aux_sym_2084 i := by
  have hh : 0 < h := h_step_17464 ▸ g.fld_2271
  have hη : 0 < η := h_step_27380 ▸ g.fld_2681
  unfold aux_sym_2427.aux_sym_3831 at aux_sym_8036
  split_ifs at aux_sym_8036 with hμ
  · obtain ⟨h1, h2⟩ := hP.2.2.2 _ _ aux_sym_8036
    refine ⟨(⌈Real.log (μ / h) / η⌉ - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico, zero_add]
      omega
    · unfold aux_sym_6503.aux_sym_2084
      rw [h_step_17464, h_step_27380]
      exact exp_log_mem_lem hh hη hμ (by omega)
  · exact absurd rfl aux_sym_8036

theorem aux_lem_771 {h η : ℝ} {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : aux_sym_6503) (h_step_17464 : g.β = h) (h_step_27380 : g.η = η) (h_step_18697 : g.K = k₁.toNat) : g.AuxNs4445 (P.aux_sym_3831 h η) := by
  have hh : 0 < h := h_step_17464 ▸ g.fld_2271
  have hη : 0 < η := h_step_27380 ▸ g.fld_2681
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hoff => ?_⟩
  · unfold aux_sym_6503.aux_sym_2084 at hμ hμ'
    rw [h_step_17464, h_step_27380] at hμ hμ'
    obtain ⟨p1, e1⟩ := log_lt_of_exp_lem hh hη hμ
    obtain ⟨p2, e2⟩ := log_lt_of_exp_lem hh hη hμ'
    unfold aux_sym_2427.aux_sym_3831
    simp only [p1, p2, ↓reduceIte, e1, e2]
  · by_contra aux_sym_8036
    obtain ⟨i, hi, hmem⟩ := finset_mem_lem_8 hP hk₀ g h_step_17464 h_step_27380 aux_sym_8036
    simp only [Finset.mem_Ico, zero_add] at hi
    exact hoff i (h_step_18697 ▸ hi.2) hmem

theorem aux_le_lem_7767 {h η : ℝ} {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) :
    AuxNs5949 m (P.aux_sym_3831 h η) ∧ ∀ j μ, P.aux_sym_3831 h η j μ ≤ 1 := by
  have hle : ∀ j μ, P.aux_sym_3831 h η j μ ≤ 1 := by
    intro j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, hle⟩
  · unfold aux_sym_2427.aux_sym_3831
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
      (((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil)
  · unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hP.2.2.1 _ _ hj
    · rfl

theorem of_nnreal_lem_477 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) {h η : ℝ}
    {A : ℝ≥0} {f : σ → ℤ → ℕ} (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 1)
    (aux_sym_7039 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1) :
    AuxNs124.nnrealDef_121 e (aux_sym_9581 h η (auxDef_10359 A f)) := by
  have h_step_50050 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hA1
  intro π j μ
  simp only [aux_sym_9581, auxDef_10359, nnrealDef_179, aux_sym_2427.aux_sym_3831, aux_sym_2427.aux_decl_583]
  by_cases h0 : 0 < μ
  · simp only [h0, ↓reduceIte]
    obtain ⟨p1, p2⟩ := aux_sym_7039 π (⌈Real.log (μ / h) / η⌉ - 1)
    generalize f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) = a at p1 p2 ⊢
    generalize f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) = b at p1 p2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | simp
    · split_ifs <;> simp [hA2]
    · split_ifs <;> first | omega | (simp; done) | (simp; right; linarith)
  · simp [h0]

end aux_sym_10207.MeasurableMeasureNs82
