module

public import Proofs.ConvexMeasure.ConvexMeasureNs1600AbsExistsPred152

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
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def coreArithmeticDef_1216 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := ⟨_, measurable_prop_lem_14 hA γ δ⟩
theorem convex_measure_eq_of_measurable_lem_130 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) {μ} (h : μ ∈ A) :
    (coreArithmeticDef_1216 hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem convex_measure_eq_of_measurable_lem_38 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : ConvexMeasureNs884 (p := p)) {μ} (h : μ ∉ A) :
    (coreArithmeticDef_1216 hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem card_eq_lem (t : ℝ≥0) (γ : ConvexMeasureNs884 (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem convex_measure_eq_lem_104 (γ δ : ConvexMeasureNs884 (p := p)) (μ) : (γ.convexMeasureDef_20 δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem witt_subspace_exists_lem_6 (γ : ConvexMeasureNs884 (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem measurable_exp_eq_of_cont_lem_2 (γ : ConvexMeasureNs884 (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end h_step_hyp_35376

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
theorem convex_measure_mem_lem_466 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem integrable_abs_integral_eq_lem (γ δ : ConvexMeasureNs884 (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := witt_subspace_exists_lem_6 γ
  obtain ⟨R', hR'⟩ := witt_subspace_exists_lem_6 δ
  refine Integrable.of_bound ((measurable_exp_eq_of_cont_lem_2 γ).mul (measurable_exp_eq_of_cont_lem_2 δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [convex_measure_mem_lem_466 B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem convex_measure_prop_lem_522 {h_eq_hyp_6376 ψ₁ ψ : ConvexMeasureNs884 (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_eq_hyp_6376.1 μ + ψ₁.1 μ) :
    ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376) (B.convex_measure_ne_zero_lem_166 ψ₁) (B.convex_measure_ne_zero_lem_166 ψ) := by
  have h₁ := B.add h_eq_hyp_6376 ψ₁ (h_eq_hyp_6376.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.convex_measure_ne_zero_lem_166 ψ) (B.convex_measure_ne_zero_lem_166 (h_eq_hyp_6376.add ψ₁)) := B.convex_measure_mem_lem_38 ((convex_measure_mem_lem_466 B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem witt_subspace_le_lem_242 {ψ ψ' : ConvexMeasureNs884 (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.integral_eq_lem_174 ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [convex_measure_mem_lem_466 B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem convex_measure_eq_of_measurable_lem_158 {A : Set ℝ} (hA : MeasurableSet A) (c : ConvexMeasureNs884 (p := p)) :
    norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_1216 hA (c.smul p) c)).f 0) ^ 2 + p * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0) ^ 2 =
      (p + 1) * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_1216 hA (c.smul p) c)) (B.convex_measure_ne_zero_lem_166 c) := by
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]
  change convex_measure_eq_lem_828 _ _ + p * convex_measure_eq_lem_828 _ _ = _
  rw [B.integral_eq_lem_164, B.integral_eq_lem_164, B.integral_eq_lem_164, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (integrable_abs_integral_eq_lem B _ _) ((integrable_abs_integral_eq_lem B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [convex_measure_eq_of_measurable_lem_130 hA _ _ h, card_eq_lem]; push_cast; ring
  · simp only [convex_measure_eq_of_measurable_lem_38 hA _ _ h]; ring

def convexMeasureDef_660 (z : OnePoint (ZMod p) → M.F) (c : ConvexMeasureNs884 (p := p)) : ℝ :=
  ((p + 1) * ∑ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 - zmodDef_400 z ^ 2) / 2 - p * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0) ^ 2
def IsZmodExistsPred (c : ConvexMeasureNs884 (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.mass_2 = 1) {z : OnePoint (ZMod p) → M.F} (hz : ConvexMeasureNs544 B z) {c : ConvexMeasureNs884 (p := p)}
  (hc : IsZmodExistsPred c)
include hM hz hc
theorem convex_measure_ne_zero_of_measurable_lem {A : Set ℝ} (hA : MeasurableSet A) : ConvexMeasureNs48 B z c (coreArithmeticDef_1216 hA (c.smul p) c) (convexMeasureDef_660 B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_1216 hA (c.smul p) c)).ConvexMeasureNs1760 := B.convex_measure_prop_lem_586 hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [convex_measure_eq_of_measurable_lem_130 hA _ _ h, card_eq_lem]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [convex_measure_eq_of_measurable_lem_38 hA _ _ h]; exact hc μ hμ
  have h₁ := hz.sum_le_lem_586 hM σ hu
  have h₂ := convex_measure_eq_of_measurable_lem_158 B hA c
  rw [zmodDef_58, convexMeasureDef_660]
  linarith

theorem convex_measure_le_lem_682 : ∃ D : ℝ, ∀ (n : ℕ) (ψ : ConvexMeasureNs884 (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      ConvexMeasureNs48 B z c ψ ((n + 1) * convexMeasureDef_660 B z c + D) := by
  obtain ⟨R, hR⟩ := witt_subspace_exists_lem_6 c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨IsSumZmodLePred8 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (convex_measure_ne_zero_of_measurable_lem hM hz hc MeasurableSet.empty).convex_measure_prop_lem_1040 (ψ := ψ)
      (witt_subspace_le_lem_242 B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [convex_measure_eq_of_measurable_lem_38 _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (coreArithmeticDef_1216 hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (coreArithmeticDef_1216 hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [convex_measure_eq_of_measurable_lem_130 hA _ _ h, card_eq_lem]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [convex_measure_eq_of_measurable_lem_38 hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.convexMeasureDef_20 (coreArithmeticDef_1216 hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (convex_measure_ne_zero_of_measurable_lem hM hz hc hA)
      (convex_measure_prop_lem_522 B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem convex_measure_prop_lem_1126 {ψ : ConvexMeasureNs884 (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    ConvexMeasureNs48 B z c ψ (convexMeasureDef_660 B z c) := fun σ => by
  obtain ⟨D, hD⟩ := convex_measure_le_lem_682 hM hz hc
  have h : ∀ n : ℕ, zmodDef_58 z c σ ψ ≤ convexMeasureDef_660 B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [card_eq_lem]; gcongr; exact (hψ μ hμ).1,
      by rw [card_eq_lem]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [convex_measure_eq_lem_6742] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (convexMeasureDef_660 B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem tendsto_abs_le_lem {h_eq_hyp_6376 : ConvexMeasureNs884 (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_eq_hyp_6376.1 μ ∧ h_eq_hyp_6376.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε})
    (fun ε _ => ((measurableSet_le (measurable_exp_eq_of_cont_lem_2 h_eq_hyp_6376) ((measurable_exp_eq_of_cont_lem_2 c).add_const _)).union
      (measurableSet_le ((measurable_exp_eq_of_cont_lem_2 c).const_mul _) ((measurable_exp_eq_of_cont_lem_2 h_eq_hyp_6376).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < h_eq_hyp_6376.1 μ := hμ'.1
    have h₂ : (h_eq_hyp_6376.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((h_eq_hyp_6376.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_eq_hyp_6376.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((h_eq_hyp_6376.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_eq_hyp_6376.1 μ)]
    · linarith [min_le_right ((h_eq_hyp_6376.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_eq_hyp_6376.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem convex_measure_prop_lem_1024 {h_eq_hyp_6376 : ConvexMeasureNs884 (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_eq_hyp_6376.1 μ ∧ h_eq_hyp_6376.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_eq_hyp_6376.1 μ ∧ h_eq_hyp_6376.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : ConvexMeasureNs884 (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_eq_hyp_6376.1 μ| ≤ ε) → ConvexMeasureNs48 B z c ψ (convexMeasureDef_660 B z c + η * ε) := by
  have lim := (tendsto_abs_le_lem h).const_mul (IsSumZmodLePred8 B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε} :=
    (measurableSet_le (measurable_exp_eq_of_cont_lem_2 h_eq_hyp_6376) ((measurable_exp_eq_of_cont_lem_2 c).add_const _)).union
      (measurableSet_le ((measurable_exp_eq_of_cont_lem_2 c).const_mul _) ((measurable_exp_eq_of_cont_lem_2 h_eq_hyp_6376).add_const _))
  set χ := coreArithmeticDef_1216 hhi (c.smul p) (coreArithmeticDef_1216 hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (h_eq_hyp_6376.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ h_eq_hyp_6376.1 μ := h₁
    have h₂' : (h_eq_hyp_6376.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, convex_measure_eq_of_measurable_lem_130 hhi _ _ hh, card_eq_lem]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, convex_measure_eq_of_measurable_lem_38 hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [convex_measure_eq_of_measurable_lem_130 hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [convex_measure_eq_of_measurable_lem_38 hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (convex_measure_prop_lem_1126 hM hz hc fun μ hμ => (key μ hμ).1).convex_measure_prop_lem_1040
    (witt_subspace_le_lem_242 B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
