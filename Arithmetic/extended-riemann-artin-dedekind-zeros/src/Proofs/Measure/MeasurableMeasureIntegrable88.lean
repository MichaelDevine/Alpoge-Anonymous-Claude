module

public import Proofs.Measure.MeasureZmodPrime60

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112

section h_step_31184
variable {p : ℕ}
open Classical in
theorem measurable_lem_61 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def aux_sym_4646 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) :=
  ⟨_, measurable_lem_61 hA γ δ⟩

theorem aux_lem_25085 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) {μ} (h : μ ∈ A) :
    (aux_sym_4646 hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem eq_of_measurable_lem_8 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) {μ} (h : μ ∉ A) :
    (aux_sym_4646 hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem aux_eq_lem_2 (t : ℝ≥0) (γ : aux_sym_4209 (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem aux_eq_lem_193 (γ δ : aux_sym_4209 (p := p)) (μ) : (γ.aux_decl_180 δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem aux_sym_385 (γ : aux_sym_4209 (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem aux_sym_8596 (γ : aux_sym_4209 (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem measurable_le_lem_4 (h_step_36782 c : aux_sym_4209 (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε} :=
  (measurableSet_le (aux_sym_8596 h_step_36782) ((aux_sym_8596 c).add_const ε)).union
    (measurableSet_le ((aux_sym_8596 c).const_mul _) ((aux_sym_8596 h_step_36782).add_const ε))

end h_step_31184

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} (B : AuxNs6157 X)

theorem aux_mem_lem_2500 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.aux_mem_lem_1392

theorem aux_sym_75 (γ δ : aux_sym_4209 (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.aux_sym_75 γ δ

theorem aux_lem_10236 {h_step_36782 ψ₁ ψ : aux_sym_4209 (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_step_36782.1 μ + ψ₁.1 μ) :
    AuxNs3724 (B.aux_sym_8338 h_step_36782) (B.aux_sym_8338 ψ₁) (B.aux_sym_8338 ψ) :=
  B.aux_lem_4160 h

theorem dist_le_lem_74 {ψ ψ' : aux_sym_4209 (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.aux_lem_341 ψ).sub (B.aux_lem_341 ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.aux_mem_lem_1392.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.aux_sym_4449 ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem aux_lem_30863 {A : Set ℝ} (hA : MeasurableSet A) (c : aux_sym_4209 (p := p)) :
    aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4646 hA (c.smul p) c)).f 0) ^ 2 + p * aux_sym_2804 ((B.aux_sym_8338 c).f 0) ^ 2 =
      (p + 1) * aux_sym_1324 (B.aux_sym_8338 (aux_sym_4646 hA (c.smul p) c)) (B.aux_sym_8338 c) := by
  have e : ∀ γ : aux_sym_4209 (p := p), aux_sym_2804 ((B.aux_sym_8338 γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (aux_sym_2604 _).symm.trans (B.aux_sym_4277 γ γ)
  set u := aux_sym_4646 hA (c.smul p) c
  rw [e, e, B.aux_sym_4277, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.aux_sym_75 u u) ((B.aux_sym_75 c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, aux_lem_25085 hA _ _ hμ, aux_eq_lem_2]; push_cast; ring
  · simp only [u, eq_of_measurable_lem_8 hA _ _ hμ]; ring

def aux_sym_8227 (z : OnePoint (ZMod p) → M.F) (c : aux_sym_4209 (p := p)) : ℝ :=
  ((p + 1) * ∑ s, aux_sym_2804 (z s) ^ 2 - aux_sym_10836 z ^ 2) / 2 - p * aux_sym_2804 ((B.aux_sym_8338 c).f 0) ^ 2
def auxDef_327 (c : aux_sym_4209 (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {z : OnePoint (ZMod p) → M.F} (hz : AuxNs1832 B z)
  {c : aux_sym_4209 (p := p)} (hc : auxDef_327 c)
include hM hz hc

theorem of_measurable_lem_24 {A : Set ℝ} (hA : MeasurableSet A) :
    AuxNs203 B z c (aux_sym_4646 hA (c.smul p) c) (aux_sym_8227 B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.aux_sym_8338 (aux_sym_4646 hA (c.smul p) c)).AuxNs5483 := B.aux_lem_11412 hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [aux_lem_25085 hA _ _ hμA, aux_eq_lem_2]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [eq_of_measurable_lem_8 hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [aux_sym_1629, aux_sym_8227]
  linarith [hz.sum_le_lem_173 hM σ hu, aux_lem_30863 B hA c]

theorem aux_le_lem_1691 : ∃ D : ℝ, ∀ (n : ℕ) (ψ : aux_sym_4209 (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      AuxNs203 B z c ψ ((n + 1) * aux_sym_8227 B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := aux_sym_385 c
  refine ⟨aux_sym_10973 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h_step_42453 : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (aux_sym_4646 MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [eq_of_measurable_lem_8 _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := dist_le_lem_74 B MeasurableSet.univ (by positivity) h_step_42453
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (of_measurable_lem_24 hM hz hc MeasurableSet.empty).of_dist_lem_15 hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := aux_sym_4646 hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have h_step_49023 : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, aux_lem_25085 hA _ _ hμA, aux_eq_lem_2], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, eq_of_measurable_lem_8 hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have aux_sym_10106 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases h_step_49023 with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have h_step_54074 : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨h_step_54074, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub h_step_54074] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (of_measurable_lem_24 hM hz hc hA).add (ih (ψ.aux_decl_180 u) fun μ hμ => (key μ hμ).2)
      (aux_lem_10236 B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem aux_lem_21377 {ψ : aux_sym_4209 (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    AuxNs203 B z c ψ (aux_sym_8227 B z c) := by
  obtain ⟨D, hD⟩ := aux_le_lem_1691 hM hz hc
  intro σ
  have key : ∀ n : ℕ, aux_sym_1629 z c σ ψ ≤ aux_sym_8227 B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [eq_of_nnreal_lem_474] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (aux_sym_8227 B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem tendsto_nhds_le_lem_11 {h_step_36782 : aux_sym_4209 (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_step_36782.1 μ ∧ h_step_36782.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (measurable_le_lem_4 h_step_36782 c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < h_step_36782.1 μ := by exact_mod_cast hlo
    have aux_sym_1247 : (h_step_36782.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((h_step_36782.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_step_36782.1 μ)
    have aux_sym_1112 := min_le_right ((h_step_36782.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_step_36782.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 aux_sym_1247))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem eventually_nhds_le_lem_4 {h_step_36782 : aux_sym_4209 (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_step_36782.1 μ ∧ h_step_36782.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_step_36782.1 μ ∧ h_step_36782.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : aux_sym_4209 (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_step_36782.1 μ| ≤ ε) →
      AuxNs203 B z c ψ (aux_sym_8227 B z c + η * ε) := by
  have hlim := (tendsto_nhds_le_lem_11 h).const_mul (aux_sym_10973 B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := measurable_le_lem_4 h_step_36782 c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (aux_sym_4646 hm h_step_36782 ψ).1 μ ∧ (aux_sym_4646 hm h_step_36782 ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (aux_sym_4646 hm h_step_36782 ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε
    · rw [aux_lem_25085 hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [eq_of_measurable_lem_8 hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := dist_le_lem_74 B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (eq_of_measurable_lem_8 hm _ _ hμA).symm
  have hb := (aux_lem_21377 hM hz hc fun μ hμ => (key μ hμ).1).of_dist_lem_15 hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end aux_sym_4249.aux_sym_1256.AuxNs4995
