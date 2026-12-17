module

public import Proofs.Measure.MeasurableMeasureIntegral5
import Proofs.Measure.MeasurableMeasureLinIndep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def aux_sym_231 (η l : ℝ) : ℝ := l * (1 + η / 2)
def aux_sym_197 (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def aux_sym_3054 (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (aux_sym_231 η l)
def aux_sym_153 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def aux_sym_5292 (η l : ℝ) : ℝ≥0 := (aux_sym_231 η l).toNNReal
def aux_sym_18 (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def aux_sym_6937 (η l : ℝ) : ℝ → ℝ≥0 := (aux_sym_3054 η l).indicator 1
structure aux_sym_5591 (p : ℕ) (η l : ℝ) : Prop where
  aux_sym_9678 : 7 ≤ p
  aux_sym_5940 : 0 < η
  aux_sym_2271 : η < 1 / 4
  aux_sym_1247 : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem aux_sym_5591.aux_sym_4805 {η l : ℝ} (h : aux_sym_5591 p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.aux_sym_2271, h.aux_sym_1247]
private theorem aux_sym_5591.aux_lt_lem_1026 {η l : ℝ} (h : aux_sym_5591 p η l) : lo η l < aux_sym_231 η l := by
  rw [lo, aux_sym_231]; nlinarith [h.aux_sym_5940, h.aux_sym_1247]
private theorem aux_sym_5591.aux_sym_6003 {η l : ℝ} (h : aux_sym_5591 p η l) : aux_sym_231 η l ≤ 9 / 8 * l := by
  rw [aux_sym_231]; nlinarith [h.aux_sym_2271, h.aux_sym_1247]
theorem aux_sym_5591.aux_subset_lem_4 {η l : ℝ} (h : aux_sym_5591 p η l) : aux_sym_3054 η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.aux_sym_4805, h.aux_sym_1247], by linarith [hμ.2, h.aux_sym_6003, h.aux_sym_1247, h.lp]⟩
theorem aux_sym_9561 (η l : ℝ) : aux_sym_5666 p (aux_sym_6937 η l) := (aux_sym_5666.const 1).aux_decl_155 measurableSet_Ioo
theorem aux_lem_4157 (η l : ℝ) : aux_sym_5666 p (aux_sym_18 η l) := by
  refine ⟨by unfold aux_sym_18; fun_prop, (aux_sym_231 η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem aux_sym_5591.integral_eq_lem_82 {η l : ℝ} (h : aux_sym_5591 p η l) (f : ℝ → ℝ) :
    ∫ μ in aux_sym_3054 η l, f μ ∂measureEnnrealDef p = ∫ μ in lo η l..aux_sym_231 η l, μ⁻¹ * f μ := by
  have aux_sym_8596 : MeasurableSet (aux_sym_3054 η l) := measurableSet_Ioo
  rw [measureEnnrealDef, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ aux_sym_8596,
    Measure.restrict_restrict aux_sym_8596, Set.inter_eq_left.2 h.aux_subset_lem_4, intervalIntegral.integral_of_le h.aux_lt_lem_1026.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun aux_sym_8596 fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.aux_subset_lem_4 hμ).1)), smul_eq_mul]
private theorem aux_sym_5591.integral_eq_lem_39 {η l : ℝ} (h : aux_sym_5591 p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = (aux_sym_231 η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (aux_sym_6937 η l μ : ℝ)) = (aux_sym_3054 η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
  rw [ind, integral_indicator (s := aux_sym_3054 η l) measurableSet_Ioo, h.integral_eq_lem_82, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.aux_lt_lem_1026.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.aux_sym_4805, h.aux_sym_1247]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem aux_sym_5591.integral_eq_lem_21 {η l : ℝ} (h : aux_sym_5591 p η l) : ∫ μ, (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = aux_sym_197 η ∧
    ∫ μ, μ * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = aux_sym_231 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.integral_eq_lem_39 0, by simpa [one_add_one_eq_two] using h.integral_eq_lem_39 1⟩
  have ind : (fun μ => (aux_sym_6937 η l μ : ℝ)) = (aux_sym_3054 η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
  have pos : 0 < lo η l := by linarith [h.aux_sym_4805, h.aux_sym_1247]
  rw [ind, integral_indicator (s := aux_sym_3054 η l) measurableSet_Ioo, h.integral_eq_lem_82]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.aux_lt_lem_1026), aux_sym_231, lo, mul_div_mul_left _ _ (by linarith [h.aux_sym_1247]), aux_sym_197]
theorem aux_sym_5591.aux_lem_369 {η l : ℝ} (h : aux_sym_5591 p η l) (μ : ℝ) :
    (aux_sym_18 η l μ : ℝ) ≤ η * l / 2 ∧ (0 < aux_sym_18 η l μ ↔ μ ∈ aux_sym_3054 η l) := by
  constructor
  · have h₁ := min_le_left (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l)
    rw [aux_sym_18, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.aux_sym_5940, h.aux_sym_1247])
    simp only [aux_sym_231, lo] at h₁ h₂ ⊢
    linarith
  · rw [aux_sym_18, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem aux_sym_5591.aux_sym_5122 {η l : ℝ} (h : aux_sym_5591 p η l) : η / 2 ≤ aux_sym_197 η ∧ aux_sym_197 η ≤ η ∧ Real.exp (aux_sym_197 η) ≤ 1 + η := by
  have h₀ := h.aux_sym_5940
  have h₁ : 0 < 1 - η / 4 := by linarith [h.aux_sym_2271]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.aux_sym_2271]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [aux_sym_197, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.aux_sym_2271]
private theorem exp_le_lem_247 {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem aux_sym_5591.integral_le_lem_24 {η l : ℝ} (h : aux_sym_5591 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in aux_sym_3054 η l, (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2 ∂measureEnnrealDef p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.aux_sym_1247]
  have hlo : 0 < lo η l := by linarith [h.aux_sym_4805]
  have h_step_39170 : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (aux_sym_231 η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (aux_sym_231 η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (aux_sym_231 η l),
      μ⁻¹ * (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((exp_le_lem_247 hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [aux_sym_18, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * aux_sym_18 η l μ) 0) ^ 2) volume (lo η l) (aux_sym_231 η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold aux_sym_18; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.aux_lt_lem_1026.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.integral_eq_lem_82]
  refine (intervalIntegral.integral_mono_on h.aux_lt_lem_1026.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (aux_sym_231 η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (aux_sym_231 η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.aux_sym_4805]))

namespace AuxNs857
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {d d' : auxDef_270 p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
include hd hγ
theorem of_zmod_finset_lem_4 (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.AuxNs3975 (y v)) (s) :
    aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v) ⊞₂ y v) s = aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s ⊞₂ aux_sym_312 p N y s ∧
    aux_sym_6129 (aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s) (aux_sym_312 p N y s) = 0 := by
  obtain ⟨B', -, aux_sym_4773, e⟩ := AuxNs5099.aux_lem_4759 B hd
  have hy' := fun v aux_sym_6589 => aux_sym_4773 _ (hy v aux_sym_6589)
  simp only [e γ hγ]
  rw [AuxNs5099.aux_eq_lem_11902 B' N s hγ, aux_sym_876]
  exact ⟨AuxNs5099.aux_lem_258 B' N s hy' hγ, (AuxNs5099.aux_sym_1605 N s hγ).aux_eq_zero_lem_234 B' (B'.aux_lem_11811.fib N y s hy')⟩
theorem of_zmod_nnreal_lem_56 {γ' : ℝ → ℝ≥0} (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_312 p N (fun v => B.F (γ + γ') (zmodDef_303 p d d' v)) s =
      aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s ⊞₂ aux_sym_312 p N (fun v => B.F γ' (zmodDef_303 p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := AuxNs5099.aux_lem_4759 B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [AuxNs5099.aux_eq_lem_11902 B' N s hγ, AuxNs5099.aux_eq_lem_11902 B' N s hγ', AuxNs5099.aux_eq_lem_11902 B' N s (hγ.add hγ'), AuxNs5099.aux_eq_lem_7460 B' N s hγ hγ' h0]
theorem card_indicator_ne_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (zmodDef_303 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (zmodDef_303 p d d' t) := by
  obtain ⟨B', -, -, e⟩ := AuxNs5099.aux_lem_4759 B hd
  have aux_sym_1605 := AuxNs5099.aux_sym_1605 N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => AuxNs5099.card_indicator_ne_zero_lem N s hμ.1 (h μ hμ)
  have h₁ : aux_sym_5666 p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).aux_sym_60 measurable_real_toNNReal
  have h₂ : aux_sym_5666 p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    aux_sym_5666.aux_decl_6.aux_decl_155 (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, AuxNs5099.aux_eq_lem_11902 B' N s hγ, AuxNs5099.aux_sym_4076, aux_sym_1605.aux_eq_lem_10364 B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact AuxNs5099.aux_eq_lem_8159 B' (aux_sym_1605.base.add (aux_sym_1605.aux_sym_10411 s)) h₁ (ne_zero_of_zmod_lem_21 s) fun μ hμ => (r μ hμ).2.2
  · exact AuxNs5099.aux_eq_lem_8159 B' (aux_sym_1605.base.add (aux_sym_1605.aux_sym_10411 t)) h₂ (ne_zero_of_zmod_lem_21 t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end AuxNs857
theorem measure_integrable_eq_zero_of_finset_lem (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, aux_sym_5666 p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (B : AuxNs857 p M) (d d' : auxDef_270 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, aux_sym_5666 p γ → ∀ s, aux_sym_2804 (aux_sym_312 p N (fun v => B.F γ (zmodDef_303 p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => AuxNs5099.zmodNnrealSumDef (AuxNs5099.hom (AuxNs5099.aux_sym_363 N) (fun _ => τ) μ)
    fun t => AuxNs5099.hom (AuxNs5099.aux_sym_10411 N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (AuxNs5099.aux_sym_1605 N _ hγ).integrable_of_measure_lem hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [AuxNs5099.zmodNnrealSumDef, (AuxNs5099.card_lem_38 N).aux_eq_zero_lem_5, (AuxNs5099.card_lem_41 N _ _).aux_eq_zero_lem_5]
  · obtain ⟨B', hm, -, e⟩ := AuxNs5099.aux_lem_4759 B hd
    simp only [e γ hγ]
    rw [AuxNs5099.aux_eq_lem_11808 N s OnePoint.infty, AuxNs5099.aux_eq_lem_11902 B' N _ hγ, AuxNs5099.aux_sym_4076, (AuxNs5099.aux_sym_1605 N _ hγ).integral_eq_lem_52, hm]
    rfl
private theorem aux_sym_5591.aux_decl_303 {η l : ℝ} (h : aux_sym_5591 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x h_step_34614 g₂ : ℝ≥0}
    (hx : x = AuxNs5099.hom (AuxNs5099.aux_sym_363 (aux_sym_1150 p)) (fun _ => l.toNNReal) μ)
    (h₆ : h_step_34614 = AuxNs5099.hom (AuxNs5099.aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = AuxNs5099.hom (AuxNs5099.aux_sym_10411 (aux_sym_1150 p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ aux_sym_153 η l ∧ x + h_step_34614 - aux_sym_153 η l = aux_sym_18 η l μ ∧ (x + h_step_34614 + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.aux_sym_1247]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [AuxNs5099.nnreal_eq_lem_20 pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (aux_sym_153 η l : ℝ) = 3 * l - aux_sym_231 η l := by
    rw [aux_sym_153, Real.coe_toNNReal _ (by nlinarith [h.aux_sym_2271]), aux_sym_231]; ring
  have h_step_23956 : (aux_sym_153 η l : ℝ) = 2 * lo η l := by rw [hθ, aux_sym_231, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * aux_sym_10664 (aux_sym_1150 p) ω) / 2 := by
    rw [hx, AuxNs5099.aux_eq_lem_5208 pos.le, AuxNs5099.card_eq_of_nnreal_lem_3, AuxNs5099.card_eq_lem_58 h.aux_sym_9678]
    change μ * (((3 : ℕ) * ω - aux_sym_10664 (aux_sym_1150 p) ω) / 2) = _
    push_cast
    linarith
  have eg : (h_step_34614 + g₂ : ℝ) = μ * aux_sym_10664 (aux_sym_1150 p) ω := by
    rw [h₆, h₂, AuxNs5099.aux_eq_lem_5208 pos.le, AuxNs5099.aux_eq_lem_5208 pos.le, ← mul_add, ← NNReal.coe_add, (AuxNs5099.zmod_eq_zero_of_nnreal_lem_2 h.aux_sym_9678 ω).1]
  have hlo := h.aux_sym_4805
  have hhi := h.aux_sym_6003
  have nn : 0 ≤ μ * aux_sym_10664 (aux_sym_1150 p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, aux_sym_18, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases aux_sym_3054 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := AuxNs5099.aux_sym_6851 h.aux_sym_9678 aux_sym_3054.1 aux_sym_3054.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, AuxNs5099.hom, ω, (AuxNs5099.eq_zero_of_nnreal_lem_26 _ _ _ fun _ => w.2).2 _ (AuxNs5099.zmod_ne_lem_5 h.aux_sym_9678).symm]
    have gp : μ * aux_sym_10664 (aux_sym_1150 p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := AuxNs5099.le_of_nnreal_lem_13 h.aux_sym_9678 (ω := ω) (by nlinarith [hμ.2, h.aux_sym_1247, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) aux_sym_3054
    have gp : 5 * (μ * aux_sym_10664 (aux_sym_1150 p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [h_step_34614.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 aux_sym_3054 with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem measurable_lin_indep_le_lem {η l : ℝ} (h : aux_sym_5591 p η l) : ∃ h_step_12601 h_step_26546 : ℝ → ℝ≥0, aux_sym_5666 p h_step_12601 ∧ aux_sym_5666 p h_step_26546 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_26546 μ ≤ aux_sym_153 η l ∧ h_step_12601 μ - aux_sym_153 η l = aux_sym_18 η l μ ∧ (h_step_12601 μ + h_step_26546 μ : ℝ) = 3 * l) ∧
    ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (B : AuxNs857 p M) (d d' : auxDef_270 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        aux_sym_312 p (aux_sym_1150 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (zmodDef_303 p d d' v)) (6 : ZMod p) =
          B.F (S.indicator h_step_12601) (zmodDef_303 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_step_26546) (zmodDef_303 p d d' (2 : ZMod p)) := by
  have hc : aux_sym_5666 p fun _ => l.toNNReal := .const _
  have aux_sym_1605 := AuxNs5099.aux_sym_1605 (aux_sym_1150 p) (6 : ZMod p) hc
  have hp := aux_sym_1605.base.add (aux_sym_1605.aux_sym_10411 (6 : ZMod p))
  have hm := aux_sym_1605.base.add (aux_sym_1605.aux_sym_10411 (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.aux_decl_303 hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := AuxNs5099.aux_lem_4759 B hd
  simp only [e _ (hc.aux_decl_155 hS)]
  rw [e _ (hp.aux_decl_155 hS), e _ (hm.aux_decl_155 hS), AuxNs5099.aux_eq_lem_11902 B' _ _ (hc.aux_decl_155 hS), AuxNs5099.aux_sym_4076,
    (AuxNs5099.aux_sym_1605 _ _ (hc.aux_decl_155 hS)).aux_eq_lem_10364 B' (AuxNs5099.zmod_ne_lem_5 h.aux_sym_9678)
      fun u h₆ h₂ μ _ => by simp [AuxNs5099.hom, (AuxNs5099.zmod_eq_zero_of_nnreal_lem_2 h.aux_sym_9678 _).2 u h₆ h₂]]
  simp only [(AuxNs5099.card_lem_38 _).indicator_eq_lem_5, (AuxNs5099.card_lem_41 _ _ _).indicator_eq_lem_5, ← Set.indicator_add']

end aux_sym_4249.aux_sym_1256
