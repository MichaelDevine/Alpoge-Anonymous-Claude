module
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureMatrixDetDefs6
public import Proofs.Measure.MeasurableLe

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs786
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem of_log_nnreal_lem_7 {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    AuxNs2219 ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem aux_le_lem_10187 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (aux_sym_338 γ e N i μ : ℝ) ≤ N / 4 := by
  simp only [aux_sym_338]
  rw [Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)]
  exact AuxNs5789.aux_le_lem_10187 (hγ μ) he N i

theorem of_measurable_lem_13 {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, aux_sym_338 γ e N i μ = 0) : AuxNs5949 n (aux_sym_338 γ e N) := by
  refine ⟨fun i => (AuxNs5789.measurable_lem_155 h_step_23577 e N i).real_toNNReal, ⟨(N : ℝ≥0) / 4, fun i μ => ?_⟩,
    fun i μ => ?_, fun i hi => funext (hz i hi)⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact aux_le_lem_10187 hγ he N i μ
  · exact Real.toNNReal_le_toNNReal (AuxNs5789.aux_lem_11652 he N (Nat.le_succ i))

theorem log_le_lem_501 {ω : AuxNs26} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : AuxNs2627 ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨aux_sym_5417, aux_sym_8976⟩ := hq ()
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have h4 : (P : ℝ) ^ n ≤ q := by
    have : (1 : ℝ) ≤ 4 * S ^ 20 := by nlinarith [one_le_pow₀ (n := 20) hS]
    nlinarith [aux_sym_8976 P hP, pow_pos (lt_of_lt_of_le one_pos hP1) n]
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (lt_of_lt_of_le one_pos hP1) n
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hpos h4
    _ ≤ S := aux_sym_5417

theorem aux_lem_21459 {ω : AuxNs26} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n) (hq : AuxNs2627 ω S n (fun _ : Unit => q)) :
    AuxNs2627 ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨aux_sym_5417, aux_sym_8976⟩ := hq α
  refine ⟨aux_sym_5417, fun P hP => le_trans ?_ (aux_sym_8976 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hS : (0 : ℝ) ≤ 4 * S ^ 20 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

theorem aux_lem_4221 {ω : AuxNs26} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : AuxNs2627 ω S n (fun _ : Unit => q₀))
    (h₁ : AuxNs2627 ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    AuxNs2627 ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁)) (h₁ α).1,
    fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem of_measurable_nnreal_lem_26 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (h_step_6425 : Measurable F) : AuxNs5949 n (fun i μ => F (a i μ)) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => h_step_6425.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hF0]

theorem of_nnreal_lem_191 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) :
    AuxNs5949 n (fun i μ => a i μ + b i μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hz' i hi]

theorem aux_lem_30064 (j : ℕ) (lo hi : ℝ) : AuxNs5949 j (aux_sym_55 j (Set.Ioc lo hi)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold aux_sym_55
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold aux_sym_55
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  · unfold aux_sym_55
    by_cases h : m + 1 < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact zero_le
  · funext μ
    unfold aux_sym_55
    rw [if_neg (by omega)]

end aux_sym_9833.AuxNs786
