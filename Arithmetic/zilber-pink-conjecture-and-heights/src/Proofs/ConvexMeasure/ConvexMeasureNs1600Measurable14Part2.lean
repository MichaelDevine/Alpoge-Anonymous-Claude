module

public import Proofs.ConvexMeasure.ConvexMeasureNs1600AbsExistsPred152Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34

section h_step_hyp_35376
variable {p : ℕ}
open Classical in
theorem measurable_prop_lem_14 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def coreArithmeticDef_1216 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) :=
  ⟨_, measurable_prop_lem_14 hA γ δ⟩

theorem convex_measure_eq_of_measurable_lem_130 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) {μ} (h : μ ∈ A) :
    (coreArithmeticDef_1216 hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem convex_measure_eq_of_measurable_lem_38 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) {μ} (h : μ ∉ A) :
    (coreArithmeticDef_1216 hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem card_eq_lem (t : ℝ≥0) (γ : ConvexMeasureNs884 (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem convex_measure_eq_lem_104 (γ δ : ConvexMeasureNs884 (p := p)) (μ) : (γ.convexMeasureDef_20 δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem witt_subspace_exists_lem_6 (γ : ConvexMeasureNs884 (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem measurable_exp_eq_of_cont_lem_2 (γ : ConvexMeasureNs884 (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem measurable_abs_le_lem_6 (h_eq_hyp_6376 c : ConvexMeasureNs884 (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε} :=
  (measurableSet_le (measurable_exp_eq_of_cont_lem_2 h_eq_hyp_6376) ((measurable_exp_eq_of_cont_lem_2 c).add_const ε)).union
    (measurableSet_le ((measurable_exp_eq_of_cont_lem_2 c).const_mul _) ((measurable_exp_eq_of_cont_lem_2 h_eq_hyp_6376).add_const ε))

end h_step_hyp_35376

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)

theorem convex_measure_mem_lem_466 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.integrable_prime_eq_zero_lem_2

theorem integrable_abs_integral_eq_lem (γ δ : ConvexMeasureNs884 (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.integrable_abs_integral_eq_lem γ δ

theorem convex_measure_prop_lem_522 {h_eq_hyp_6376 ψ₁ ψ : ConvexMeasureNs884 (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_eq_hyp_6376.1 μ + ψ₁.1 μ) :
    ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376) (B.convex_measure_ne_zero_lem_166 ψ₁) (B.convex_measure_ne_zero_lem_166 ψ) :=
  B.convex_measure_prop_lem_230 h

theorem witt_subspace_le_lem_242 {ψ ψ' : ConvexMeasureNs884 (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.convex_measure_eq_lem_80 ψ).sub (B.convex_measure_eq_lem_80 ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.integrable_prime_eq_zero_lem_2.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.integral_eq_lem_174 ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem convex_measure_eq_of_measurable_lem_158 {A : Set ℝ} (hA : MeasurableSet A) (c : ConvexMeasureNs884 (p := p)) :
    norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_1216 hA (c.smul p) c)).f 0) ^ 2 + p * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0) ^ 2 =
      (p + 1) * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_1216 hA (c.smul p) c)) (B.convex_measure_ne_zero_lem_166 c) := by
  have e : ∀ γ : ConvexMeasureNs884 (p := p), norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (convex_measure_eq_zero_lem_266 _).symm.trans (B.integral_eq_lem_164 γ γ)
  set u := coreArithmeticDef_1216 hA (c.smul p) c
  rw [e, e, B.integral_eq_lem_164, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.integrable_abs_integral_eq_lem u u) ((B.integrable_abs_integral_eq_lem c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, convex_measure_eq_of_measurable_lem_130 hA _ _ hμ, card_eq_lem]; push_cast; ring
  · simp only [u, convex_measure_eq_of_measurable_lem_38 hA _ _ hμ]; ring

def convexMeasureDef_660 (z : OnePoint (ZMod p) → M.F) (c : ConvexMeasureNs884 (p := p)) : ℝ :=
  ((p + 1) * ∑ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 - zmodDef_400 z ^ 2) / 2 - p * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0) ^ 2
def IsZmodExistsPred (c : ConvexMeasureNs884 (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.mass_2 = 1) {z : OnePoint (ZMod p) → M.F} (hz : ConvexMeasureNs544 B z)
  {c : ConvexMeasureNs884 (p := p)} (hc : IsZmodExistsPred c)
include hM hz hc

theorem convex_measure_ne_zero_of_measurable_lem {A : Set ℝ} (hA : MeasurableSet A) :
    ConvexMeasureNs48 B z c (coreArithmeticDef_1216 hA (c.smul p) c) (convexMeasureDef_660 B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_1216 hA (c.smul p) c)).ConvexMeasureNs1760 := B.convex_measure_prop_lem_586 hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [convex_measure_eq_of_measurable_lem_130 hA _ _ hμA, card_eq_lem]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [convex_measure_eq_of_measurable_lem_38 hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [zmodDef_58, convexMeasureDef_660]
  linarith [hz.sum_le_lem_586 hM σ hu, convex_measure_eq_of_measurable_lem_158 B hA c]

theorem convex_measure_le_lem_682 : ∃ D : ℝ, ∀ (n : ℕ) (ψ : ConvexMeasureNs884 (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      ConvexMeasureNs48 B z c ψ ((n + 1) * convexMeasureDef_660 B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := witt_subspace_exists_lem_6 c
  refine ⟨IsSumZmodLePred8 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h_step_hyp_47996 : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (coreArithmeticDef_1216 MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [convex_measure_eq_of_measurable_lem_38 _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := witt_subspace_le_lem_242 B MeasurableSet.univ (by positivity) h_step_hyp_47996
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (convex_measure_ne_zero_of_measurable_lem hM hz hc MeasurableSet.empty).convex_measure_prop_lem_1040 hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := coreArithmeticDef_1216 hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have h_mem_hyp_3830 : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, convex_measure_eq_of_measurable_lem_130 hA _ _ hμA, card_eq_lem], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, convex_measure_eq_of_measurable_lem_38 hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have core_arithmetic_eq_lem_23628 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases h_mem_hyp_3830 with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have h_step_hyp_61118 : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨h_step_hyp_61118, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub h_step_hyp_61118] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (convex_measure_ne_zero_of_measurable_lem hM hz hc hA).add (ih (ψ.convexMeasureDef_20 u) fun μ hμ => (key μ hμ).2)
      (convex_measure_prop_lem_522 B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem convex_measure_prop_lem_1126 {ψ : ConvexMeasureNs884 (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    ConvexMeasureNs48 B z c ψ (convexMeasureDef_660 B z c) := by
  obtain ⟨D, hD⟩ := convex_measure_le_lem_682 hM hz hc
  intro σ
  have key : ∀ n : ℕ, zmodDef_58 z c σ ψ ≤ convexMeasureDef_660 B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [convex_measure_eq_lem_6742] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (convexMeasureDef_660 B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem tendsto_abs_le_lem {h_eq_hyp_6376 : ConvexMeasureNs884 (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_eq_hyp_6376.1 μ ∧ h_eq_hyp_6376.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (measurable_abs_le_lem_6 h_eq_hyp_6376 c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < h_eq_hyp_6376.1 μ := by exact_mod_cast hlo
    have sqrtNormIntegralDef : (h_eq_hyp_6376.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((h_eq_hyp_6376.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_eq_hyp_6376.1 μ)
    have log_sum_prod_exists_lem := min_le_right ((h_eq_hyp_6376.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_eq_hyp_6376.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 sqrtNormIntegralDef))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem convex_measure_prop_lem_1024 {h_eq_hyp_6376 : ConvexMeasureNs884 (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_eq_hyp_6376.1 μ ∧ h_eq_hyp_6376.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_eq_hyp_6376.1 μ ∧ h_eq_hyp_6376.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : ConvexMeasureNs884 (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_eq_hyp_6376.1 μ| ≤ ε) →
      ConvexMeasureNs48 B z c ψ (convexMeasureDef_660 B z c + η * ε) := by
  have hlim := (tendsto_abs_le_lem h).const_mul (IsSumZmodLePred8 B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := measurable_abs_le_lem_6 h_eq_hyp_6376 c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (coreArithmeticDef_1216 hm h_eq_hyp_6376 ψ).1 μ ∧ (coreArithmeticDef_1216 hm h_eq_hyp_6376 ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (coreArithmeticDef_1216 hm h_eq_hyp_6376 ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε
    · rw [convex_measure_eq_of_measurable_lem_130 hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [convex_measure_eq_of_measurable_lem_38 hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := witt_subspace_le_lem_242 B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (convex_measure_eq_of_measurable_lem_38 hm _ _ hμA).symm
  have hb := (convex_measure_prop_lem_1126 hM hz hc fun μ hμ => (key μ hμ).1).convex_measure_prop_lem_1040 hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
