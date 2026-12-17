module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodLog26
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurablePrimeNnreal2
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Measure.MeasureLogNnreal13
public import Proofs.Measure.MeasureExpLog20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs4689

section AuxNs6593

variable {r : ℕ}

private theorem le_of_nnreal_lem_89 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ aux_sym_8122 a b j μ := le_max_left _ _

private theorem le_of_nnreal_lem_23 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : aux_sym_8122 a b j μ ≤ 3 * a * b j μ := by
  unfold aux_sym_8122
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem aux_le_lem_237 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have aux_sym_8385 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_step_48525⟩ | ⟨h1, h_step_48525⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := aux_sym_8385

private theorem le_of_nnreal_lem_88 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + aux_sym_8122 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + aux_sym_8122 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := aux_le_lem_237 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (aux_sym_8122 a b j' μ - aux_sym_8122 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(aux_sym_8122 a b j' μ - aux_sym_8122 a b j μ) * ρ| := le_abs_self _
      _ = |aux_sym_8122 a b j' μ - aux_sym_8122 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

private theorem aux_le_lem_7380 (i : Fin (r + 1)) : |AuxNs829.aux_sym_7793 r i| ≤ r / 2 := by
  unfold AuxNs829.aux_sym_7793
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end AuxNs6593

private theorem of_nnreal_lem_328 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 m b) (hmn : m ≤ n) :
    aux_sym_9833.AuxNs5949 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem of_nnreal_lem_369 {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (h_step_23559 : aux_sym_9833.AuxNs5949 n b)
    (h_step_13127 : aux_sym_9833.AuxNs5949 n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    auxDef_3059 n (nnrealIndicatorDef_4 r a b c) := by
  obtain ⟨aux_sym_4348, ⟨aux_sym_9057, h_step_16121⟩, hba, hbz⟩ := h_step_23559
  obtain ⟨aux_sym_7610, ⟨aux_sym_7990, hBc⟩, hca, hcz⟩ := h_step_13127
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (aux_sym_7990 + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := aux_sym_4348 m
    have hc := aux_sym_7610 m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold aux_sym_8122
    fun_prop
  · simp only [nnrealIndicatorDef_4, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ aux_sym_7990 := by exact_mod_cast hBc m μ
      have h_step_27555 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have aux_sym_989 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := le_of_nnreal_lem_89 a b m μ
      have hg := le_of_nnreal_lem_23 ha b m μ
      have hρ := (abs_le.mp (aux_le_lem_7380 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : aux_sym_8122 a b m μ * AuxNs829.aux_sym_7793 r i ≤ aux_sym_8122 a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : aux_sym_8122 a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * aux_sym_7990 := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left h_step_27555 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [nnrealIndicatorDef_4, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h_step_50498 : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have aux_sym_989 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := le_of_nnreal_lem_88 (r := r) ha b (hba m μ) (aux_le_lem_7380 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have aux_sym_989 : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : aux_sym_8122 a b m μ = 0 := by
      unfold aux_sym_8122
      rw [aux_sym_989]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [nnrealIndicatorDef_4, Set.indicator, Pi.zero_apply]
    rw [hg, aux_sym_989, hc0]
    simp

theorem nnreal_eq_zero_lem_16 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)) →
    (∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) → (∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) →
    (∀ x : aux_sym_4585 Φ β r, aux_sym_9833.AuxNs5949 sc.n (MeasureZmodNs58.aux_sym_3884 h η β r h_step_51540 x)) ∧
    (∀ α, auxDef_3059 sc.n (nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((h_step_51540 α).aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η))) ∧
    (∀ α, auxDef_3059 sc.n (fun l : Fin (aux_sym_637 β r + 1) => (auxDef_6766 (β := β) h η h_step_51540 (α, l)).aux_sym_3831 h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_51540 hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have h_step_6258 : ∀ α, (h_step_51540 α).AuxNs149 r k₀ (logDef_79 η) := fun α =>
    aux_lem_27548 hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact AuxNs3473.of_nnreal_lem_244 (aux_sym_2427.aux_lem_32991 (h_step_6258 x.1) h η) hrn _
  · have hc : aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η = (r : ℝ≥0) • (h_step_51540 α).aux_sym_3831 h η := by
      funext j μ
      simp only [aux_sym_2427.aux_sym_3831, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine of_nnreal_lem_369 (by unfold aux_sym_9400; linarith [hN.h_pos])
      (of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (h_step_6258 α) h η) hrn)
      (AuxNs3473.of_nnreal_lem_244 (aux_sym_2427.aux_lem_32991 (h_step_6258 α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [aux_sym_2427.aux_sym_3831]
      split_ifs
      · exact (h_step_6258 α).2.1 _ _
      · exact zero_le_one
    · simp only [aux_sym_2427.aux_sym_3831, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (aux_lem_12938 hN (h_step_6258 α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end aux_sym_10207.AuxNs200.AuxNs1915
