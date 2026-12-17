module
public import Proofs.Measure.MeasureIntegralZmod16
public import Proofs.Polynomial.PolyZmodPrime9
public import Proofs.Measure.MeasurableMeasureZmodLt4
public import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.MeasurableMeasureNs26
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.Cone.MeasurableMeasureNs96

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem measurable_lem_7 : MeasurableSet (aux_decl_165 p) := by
  unfold aux_sym_4249.AuxNs4096.aux_decl_165
  exact measurableSet_Ioo

theorem nnreal_le_lem_82 (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem aux_le_lem_8014 {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem card_sum_le_lem_28 {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem zmod_continuous_of_finset_lem (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => aux_sym_3839 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (sum_le_lem_360 N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem measurable_of_zmod_nnreal_lem_3 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (zmodNnrealFinsetDef_25 N d m) := by
  unfold zmodNnrealFinsetDef_25
  exact measurable_real_toNNReal.mul ((zmod_continuous_of_finset_lem N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem sum_le_of_zmod_nnreal_lem_9 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (zmodNnrealFinsetDef_25 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold zmodNnrealFinsetDef_25
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (sum_le_lem_209 N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem sum_le_of_zmod_nnreal_lem_11 (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(zmodNnrealFinsetDef_25 N d' m μ : ℝ) - zmodNnrealFinsetDef_25 N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold zmodNnrealFinsetDef_25
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (sum_le_lem_360 N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem sum_eq_lem_878 (m : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (zmodNnrealFinsetDef_12 N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + zmodNnrealFinsetDef_13 N (a - c) m μ) / 2 := by
  simp only [zmodNnrealFinsetDef_12, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem sum_eq_lem_428 (m : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (zmodNnrealFinsetDef_26 N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - zmodNnrealFinsetDef_13 N (a - c) m μ) 0 / 2 := by
  simp only [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem integrable_lem_24 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ aux_decl_165 p, |f μ| ≤ C) :
    IntegrableOn f (aux_decl_165 p) (measureEnnrealDef p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurable_lem_7 fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem sum_le_lem_324 (ha : ∀ v, AuxNs5949 n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose aux_sym_7615 h_step_37978 using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (aux_sym_7615 v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (h_step_37978 v m μ)⟩

theorem sum_le_lem_329 (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem integrable_lem_60 (ha : ∀ v, AuxNs5949 n (a v)) (hc : ∀ v, AuxNs5949 n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (zmodNnrealFinsetDef_25 N (a - c) m μ : ℝ) ^ 2 - (zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) ^ 2) (aux_decl_165 p) (measureEnnrealDef p) := by
  obtain ⟨B, -, hB⟩ := sum_le_lem_324 (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine integrable_lem_24 (((measurable_of_zmod_nnreal_lem_3 hd).coe_nnreal_real.pow_const 2).sub
    ((measurable_lem_50 ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := aux_lt_lem_139 hμ
  have hs := (sum_le_of_zmod_nnreal_lem_9 (N := N) (a - c) m μ).trans ((sum_le_lem_329 m μ).trans (hB m μ))
  have hi := (sum_le_of_zmod_nnreal_lem_6 (N := N) (a - c) m h0.le).trans ((sum_le_lem_329 m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (zmodNnrealFinsetDef_25 N (a - c) m μ)
  have aux_sym_8999 := NNReal.coe_nonneg (zmodNnrealFinsetDef_13 N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem aux_le_lem_8714 {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem aux_le_lem_7963 {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ aux_decl_165 p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    aux_sym_6029 p n X' X ≤ n * (C * (measureEnnrealDef p).real Set.univ) := by
  unfold aux_sym_6029
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold aux_decl_804
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hC]

theorem integral_eq_of_nnreal_lem_3 (f : ℝ → ℝ≥0) : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p f) = ∫ μ in aux_decl_165 p, (f μ : ℝ) ^ 2 ∂measureEnnrealDef p := by
  unfold integralPrimeNnrealDef aux_sym_9833.aux_sym_23
  rw [← integral_indicator measurable_lem_7]
  congr 1
  funext μ
  by_cases h : μ ∈ aux_decl_165 p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem zmod_nnreal_le_lem_6 (hW : auxDef_5356) (ha : ∀ v, AuxNs5949 n (a v)) (hc : ∀ v, AuxNs5949 n (c v))
    (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, AuxNs5949 n (a' v)) →
      (∀ v, AuxNs5949 n (c' v)) → (∀ v i, ∀ μ ∈ aux_decl_165 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ aux_decl_165 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |integralZmodPrimeDef p n N a' c' - integralZmodPrimeDef p n N a c| ≤ K * δ ∧
        aux_sym_6029 p n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_12 N a c) ≤ K * δ ∧ aux_sym_6029 p n (zmodNnrealFinsetDef_26 N a' c') (zmodNnrealFinsetDef_26 N a c) ≤ K * δ := by
  obtain ⟨AuxStruct50, h_step_27672, hBs⟩ := sum_le_lem_324 (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((measureEnnrealDef p).restrict (aux_decl_165 p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (measureEnnrealDef p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * AuxStruct50 + N.card) * ((measureEnnrealDef p).restrict (aux_decl_165 p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (measureEnnrealDef p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ h_step_42453
  have hK1 : 0 ≤ 2 * n * N.card * (2 * AuxStruct50 + N.card) * ((measureEnnrealDef p).restrict (aux_decl_165 p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (measureEnnrealDef p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have h_step_12493 : ∀ m, ∀ μ ∈ aux_decl_165 p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => card_sum_le_lem_28 fun v _ => by
      obtain ⟨h1, h2⟩ := h_step_42453 v m μ hμ
      rw [hsub, hsub]
      refine (nnreal_le_lem_82 _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ aux_decl_165 p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (card_sum_le_lem_28 fun v _ => ?_)
    obtain ⟨h1, h2⟩ := h_step_42453 v m μ hμ
    have h_step_48525 := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h_step_48525.1, h_step_48525.2, h2'.1, h2'.2]
  have h_step_43943 : ∀ m, ∀ μ ∈ aux_decl_165 p, |(zmodNnrealFinsetDef_13 N (a' - c') m μ : ℝ) - zmodNnrealFinsetDef_13 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (sum_le_of_zmod_nnreal_lem_8 _ _ m m μ).trans (h_step_12493 m μ hμ)
  have h_step_33241 : ∀ m, ∀ μ ∈ aux_decl_165 p, |(zmodNnrealFinsetDef_25 N (a' - c') m μ : ℝ) - zmodNnrealFinsetDef_25 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (sum_le_of_zmod_nnreal_lem_11 _ _ m μ).trans (h_step_12493 m μ hμ)
  have h_step_35582 : ∀ m, ∀ μ ∈ aux_decl_165 p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ AuxStruct50 + N.card := fun m μ hμ => by
    refine (sum_le_lem_329 m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (h_step_42453 v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ aux_decl_165 p, |((zmodNnrealFinsetDef_25 N (a' - c') m μ : ℝ) ^ 2 - (zmodNnrealFinsetDef_13 N (a' - c') m μ : ℝ) ^ 2) -
      ((zmodNnrealFinsetDef_25 N (a - c) m μ : ℝ) ^ 2 - (zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * AuxStruct50 + N.card)) := fun m μ hμ => by
    have h0 := (aux_lt_lem_139 hμ).le
    have h_step_33835 := (sum_le_lem_329 (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := aux_le_lem_8014 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_step_33241 m μ hμ)
      (add_le_add ((sum_le_of_zmod_nnreal_lem_9 _ m μ).trans (h_step_35582 m μ hμ)) ((sum_le_of_zmod_nnreal_lem_9 _ m μ).trans h_step_33835))
    have e2 := aux_le_lem_8014 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_step_43943 m μ hμ)
      (add_le_add ((sum_le_of_zmod_nnreal_lem_6 _ m h0).trans (h_step_35582 m μ hμ)) ((sum_le_of_zmod_nnreal_lem_6 _ m h0).trans h_step_33835))
    have h_step_44587 := abs_le.mp e1
    have h_step_21217 := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [h_step_44587.1, h_step_44587.2, h_step_21217.1, h_step_21217.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold integralZmodPrimeDef
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in aux_decl_165 p, ((zmodNnrealFinsetDef_25 N (a' - c') m μ : ℝ) ^ 2 - (zmodNnrealFinsetDef_13 N (a' - c') m μ : ℝ) ^ 2) ∂measureEnnrealDef p) -
          ∫ μ in aux_decl_165 p, ((zmodNnrealFinsetDef_25 N (a - c) m μ : ℝ) ^ 2 - (zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) ^ 2) ∂measureEnnrealDef p| ≤
        2 * (N.card * (2 * δ) * (2 * AuxStruct50 + N.card)) * ((measureEnnrealDef p).restrict (aux_decl_165 p)).real Set.univ := fun m _ => by
      rw [← integral_sub (integrable_lem_60 ha' hc' m) (integrable_lem_60 ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurable_lem_7
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (aux_le_lem_7963 (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      aux_le_lem_8714 hk hδ hδ1 ?_).trans ?_
    · rw [sum_eq_lem_878 m hμ, sum_eq_lem_878 m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_step_43943 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (aux_le_lem_7963 (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      aux_le_lem_8714 hk hδ hδ1 ?_).trans ?_
    · rw [sum_eq_lem_428 m hμ, sum_eq_lem_428 m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_step_43943 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem integral_finset_mem_lem_4 (hW : auxDef_5356) (ha : ∀ v, AuxNs5949 n (a v)) (hc : ∀ v, AuxNs5949 n (c v))
    (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    aux_decl_156 p n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_12 N a c) + aux_decl_156 p n (zmodNnrealFinsetDef_26 N a c) (zmodNnrealFinsetDef_26 N a c) + integralZmodPrimeDef p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (zmodNnrealFinsetDef_25 N (a - c) m μ : ℝ) ^ 2) ∂measureEnnrealDef p := by
  obtain ⟨aux_sym_7615, -, h_step_37978⟩ := sum_le_lem_324 (N := N) ha
  obtain ⟨aux_sym_7990, -, hBc⟩ := sum_le_lem_324 (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ aux_sym_7615 + aux_sym_7990 := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (h_step_37978 m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ aux_decl_165 p, (zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (sum_le_lem_253 (N := N) (a := a) (c := c) m (aux_lt_lem_139 hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ aux_decl_165 p, (zmodNnrealFinsetDef_26 N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - zmodNnrealFinsetDef_13 N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [sum_eq_lem_428 m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have h_step_19773 : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have h_step_52638 : ∀ m, Measurable (zmodNnrealFinsetDef_12 N a c m) := fun m => by
    simp only [zmodNnrealFinsetDef_12, aux_sym_9833.aux_sym_23]
    exact (((h_step_19773 m).add (measurable_lem_50 ha hc m)).div_const 2).indicator measurable_lem_7
  have h_step_34844 : ∀ m, Measurable (zmodNnrealFinsetDef_26 N a c m) := fun m => by
    simp only [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23]
    exact (((h_step_19773 m).sub (measurable_lem_50 ha hc m)).div_const 2).indicator measurable_lem_7
  have h_step_2835 : ∀ m, IntegrableOn (fun μ => (zmodNnrealFinsetDef_12 N a c m μ : ℝ) ^ 2) (aux_decl_165 p) (measureEnnrealDef p) := fun m =>
    integrable_lem_24 ((h_step_52638 m).coe_nnreal_real.pow_const 2) ((aux_sym_7615 + aux_sym_7990) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), sum_eq_lem_878 m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (zmodNnrealFinsetDef_13 N (a - c) m μ)
      nlinarith
  have aux_sym_2572 : ∀ m, IntegrableOn (fun μ => (zmodNnrealFinsetDef_26 N a c m μ : ℝ) ^ 2) (aux_decl_165 p) (measureEnnrealDef p) := fun m =>
    integrable_lem_24 ((h_step_34844 m).coe_nnreal_real.pow_const 2) ((aux_sym_7615 + aux_sym_7990) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (zmodNnrealFinsetDef_13 N (a - c) m μ)
      nlinarith
  simp only [aux_decl_156, integralZmodPrimeDef, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (zmodNnrealFinsetDef_12 N a c m μ : ℝ) ^ 2 + (zmodNnrealFinsetDef_26 N a c m μ : ℝ) ^ 2) (aux_decl_165 p) (measureEnnrealDef p) :=
    (h_step_2835 m).add (aux_sym_2572 m)
  rw [integral_eq_of_nnreal_lem_3, integral_eq_of_nnreal_lem_3, ← integral_const_mul, ← integral_add (h_step_2835 m) (aux_sym_2572 m),
    ← integral_add hAC ((integrable_lem_60 ha hc m).const_mul _)]
  refine setIntegral_congr_fun measurable_lem_7 fun μ hμ => ?_
  rw [sum_eq_lem_878 m hμ, hC m μ hμ]
  ring

end aux_sym_9833.Cone.MeasurableMeasureNs26
