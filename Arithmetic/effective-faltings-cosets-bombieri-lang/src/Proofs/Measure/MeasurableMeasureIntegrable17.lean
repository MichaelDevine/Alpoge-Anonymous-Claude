module

public import Proofs.Measure.MeasureZmodPrime2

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
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def aux_sym_4646 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := ⟨_, measurable_lem_61 hA γ δ⟩
theorem aux_lem_25085 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) {μ} (h : μ ∈ A) :
    (aux_sym_4646 hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem eq_of_measurable_lem_8 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : aux_sym_4209 (p := p)) {μ} (h : μ ∉ A) :
    (aux_sym_4646 hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem aux_eq_lem_2 (t : ℝ≥0) (γ : aux_sym_4209 (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem aux_eq_lem_193 (γ δ : aux_sym_4209 (p := p)) (μ) : (γ.aux_decl_180 δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem aux_sym_385 (γ : aux_sym_4209 (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem aux_sym_8596 (γ : aux_sym_4209 (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end h_step_31184

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} (B : AuxNs6157 X)
theorem aux_mem_lem_2500 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem aux_sym_75 (γ δ : aux_sym_4209 (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := aux_sym_385 γ
  obtain ⟨R', hR'⟩ := aux_sym_385 δ
  refine Integrable.of_bound ((aux_sym_8596 γ).mul (aux_sym_8596 δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [aux_mem_lem_2500 B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem aux_lem_10236 {h_step_36782 ψ₁ ψ : aux_sym_4209 (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_step_36782.1 μ + ψ₁.1 μ) :
    AuxNs3724 (B.aux_sym_8338 h_step_36782) (B.aux_sym_8338 ψ₁) (B.aux_sym_8338 ψ) := by
  have h₁ := B.add h_step_36782 ψ₁ (h_step_36782.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.aux_sym_8338 ψ) (B.aux_sym_8338 (h_step_36782.add ψ₁)) := B.aux_lem_1367 ((aux_mem_lem_2500 B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem dist_le_lem_74 {ψ ψ' : aux_sym_4209 (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.aux_sym_4449 ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [aux_mem_lem_2500 B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem aux_lem_30863 {A : Set ℝ} (hA : MeasurableSet A) (c : aux_sym_4209 (p := p)) :
    aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4646 hA (c.smul p) c)).f 0) ^ 2 + p * aux_sym_2804 ((B.aux_sym_8338 c).f 0) ^ 2 =
      (p + 1) * aux_sym_1324 (B.aux_sym_8338 (aux_sym_4646 hA (c.smul p) c)) (B.aux_sym_8338 c) := by
  rw [← aux_sym_2604, ← aux_sym_2604]
  change aux_sym_1324 _ _ + p * aux_sym_1324 _ _ = _
  rw [B.aux_sym_4277, B.aux_sym_4277, B.aux_sym_4277, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (aux_sym_75 B _ _) ((aux_sym_75 B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [aux_lem_25085 hA _ _ h, aux_eq_lem_2]; push_cast; ring
  · simp only [eq_of_measurable_lem_8 hA _ _ h]; ring

def aux_sym_8227 (z : OnePoint (ZMod p) → M.F) (c : aux_sym_4209 (p := p)) : ℝ :=
  ((p + 1) * ∑ s, aux_sym_2804 (z s) ^ 2 - aux_sym_10836 z ^ 2) / 2 - p * aux_sym_2804 ((B.aux_sym_8338 c).f 0) ^ 2
def auxDef_327 (c : aux_sym_4209 (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {z : OnePoint (ZMod p) → M.F} (hz : AuxNs1832 B z) {c : aux_sym_4209 (p := p)}
  (hc : auxDef_327 c)
include hM hz hc
theorem of_measurable_lem_24 {A : Set ℝ} (hA : MeasurableSet A) : AuxNs203 B z c (aux_sym_4646 hA (c.smul p) c) (aux_sym_8227 B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.aux_sym_8338 (aux_sym_4646 hA (c.smul p) c)).AuxNs5483 := B.aux_lem_11412 hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [aux_lem_25085 hA _ _ h, aux_eq_lem_2]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [eq_of_measurable_lem_8 hA _ _ h]; exact hc μ hμ
  have h₁ := hz.sum_le_lem_173 hM σ hu
  have h₂ := aux_lem_30863 B hA c
  rw [aux_sym_1629, aux_sym_8227]
  linarith

theorem aux_le_lem_1691 : ∃ D : ℝ, ∀ (n : ℕ) (ψ : aux_sym_4209 (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      AuxNs203 B z c ψ ((n + 1) * aux_sym_8227 B z c + D) := by
  obtain ⟨R, hR⟩ := aux_sym_385 c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨aux_sym_10973 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (of_measurable_lem_24 hM hz hc MeasurableSet.empty).of_dist_lem_15 (ψ := ψ)
      (dist_le_lem_74 B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [eq_of_measurable_lem_8 _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (aux_sym_4646 hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (aux_sym_4646 hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [aux_lem_25085 hA _ _ h, aux_eq_lem_2]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [eq_of_measurable_lem_8 hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.aux_decl_180 (aux_sym_4646 hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (of_measurable_lem_24 hM hz hc hA)
      (aux_lem_10236 B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem aux_lem_21377 {ψ : aux_sym_4209 (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    AuxNs203 B z c ψ (aux_sym_8227 B z c) := fun σ => by
  obtain ⟨D, hD⟩ := aux_le_lem_1691 hM hz hc
  have h : ∀ n : ℕ, aux_sym_1629 z c σ ψ ≤ aux_sym_8227 B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [aux_eq_lem_2]; gcongr; exact (hψ μ hμ).1,
      by rw [aux_eq_lem_2]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [eq_of_nnreal_lem_474] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (aux_sym_8227 B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem tendsto_nhds_le_lem_11 {h_step_36782 : aux_sym_4209 (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_step_36782.1 μ ∧ h_step_36782.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε})
    (fun ε _ => ((measurableSet_le (aux_sym_8596 h_step_36782) ((aux_sym_8596 c).add_const _)).union
      (measurableSet_le ((aux_sym_8596 c).const_mul _) ((aux_sym_8596 h_step_36782).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < h_step_36782.1 μ := hμ'.1
    have h₂ : (h_step_36782.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((h_step_36782.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_step_36782.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((h_step_36782.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_step_36782.1 μ)]
    · linarith [min_le_right ((h_step_36782.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_step_36782.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem eventually_nhds_le_lem_4 {h_step_36782 : aux_sym_4209 (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_step_36782.1 μ ∧ h_step_36782.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_step_36782.1 μ ∧ h_step_36782.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : aux_sym_4209 (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_step_36782.1 μ| ≤ ε) → AuxNs203 B z c ψ (aux_sym_8227 B z c + η * ε) := by
  have lim := (tendsto_nhds_le_lem_11 h).const_mul (aux_sym_10973 B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε} :=
    (measurableSet_le (aux_sym_8596 h_step_36782) ((aux_sym_8596 c).add_const _)).union
      (measurableSet_le ((aux_sym_8596 c).const_mul _) ((aux_sym_8596 h_step_36782).add_const _))
  set χ := aux_sym_4646 hhi (c.smul p) (aux_sym_4646 hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (h_step_36782.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_step_36782.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ h_step_36782.1 μ := h₁
    have h₂' : (h_step_36782.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, aux_lem_25085 hhi _ _ hh, aux_eq_lem_2]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, eq_of_measurable_lem_8 hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [aux_lem_25085 hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [eq_of_measurable_lem_8 hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (aux_lem_21377 hM hz hc fun μ hμ => (key μ hμ).1).of_dist_lem_15
    (dist_le_lem_74 B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end aux_sym_4249.aux_sym_1256.AuxNs4995
