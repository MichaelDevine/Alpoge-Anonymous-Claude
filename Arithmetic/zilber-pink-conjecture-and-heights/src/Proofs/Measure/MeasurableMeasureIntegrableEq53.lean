module

public import Proofs.Measure.MeasureIntegrableIntegralEq79

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {η l : ℝ}

theorem aux_eq_lem_8295 {μ : ℝ} (hμ : μ ∈ aux_sym_3054 η l) : aux_sym_6937 η l μ = 1 := by simp [aux_sym_6937, hμ]

theorem aux_eq_zero_lem_2121 {μ : ℝ} (hμ : μ ∉ aux_sym_3054 η l) : aux_sym_6937 η l μ = 0 := by simp [aux_sym_6937, hμ]

omit [Fact p.Prime] in
theorem aux_sym_10720 (h : aux_sym_5591 p η l) : 0 < lo η l := mul_pos (by linarith [h.aux_decl_269]) (by linarith [h.aux_sym_2271])

omit [Fact p.Prime] in
theorem aux_sym_7786 (h : aux_sym_5591 p η l) : aux_sym_231 η l = lo η l * Real.exp (aux_sym_197 η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.aux_sym_2271]
  rw [aux_sym_197, Real.exp_log (div_pos (by linarith [h.aux_sym_5940]) h1), lo, aux_sym_231, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : AuxNs857 p M) (hm : B.m = measureEnnrealDef p) (h : aux_sym_5591 p η l) {d : auxDef_270 p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : aux_sym_5666 p a) (ha' : aux_sym_5666 p a')
private theorem aux_mem_lem_1392 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.aux_eq_zero_lem_292

private theorem aux_eq_lem_6965 (μ : ℝ) : (aux_sym_6937 η l μ : ℝ) ^ 2 = aux_sym_6937 η l μ := by
  by_cases w : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, w]

private theorem integrable_lem_59 (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (aux_sym_6937 η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : aux_sym_3054 η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (aux_sym_3054 η l))) using 1
  · funext μ; by_cases w : μ ∈ aux_sym_3054 η l <;> simp_all [aux_sym_6937, aux_sym_3054]
  · infer_instance

include hm h in
private theorem aux_lem_13353 (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * aux_sym_6937 η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * aux_sym_197 η + 2 * A * b * (aux_sym_231 η l - lo η l) + b ^ 2 * ((aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.integral_eq_lem_21
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (aux_sym_6937 η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * aux_sym_6937 η l μ) + b ^ 2 * (μ ^ 2 * aux_sym_6937 η l μ) ∂B.m :=
    integral_congr_ae ((aux_mem_lem_1392 B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, aux_eq_lem_6965]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrable_lem_59 B _ _ | exact (integrable_lem_59 B _ _).add (integrable_lem_59 B _ _)

include hm h hd ha ha'
theorem dist_lem_12 (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * aux_sym_6937 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * aux_sym_197 η + 2 * A * b * (aux_sym_231 η l - lo η l) + b ^ 2 * ((aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2) :=
  (dist_eq_lem_139 B ha ha' hd).trans (aux_lem_13353 B hm h _ A b e)

omit ha' in
theorem aux_lem_6493 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * aux_sym_6937 η l μ) :
    aux_sym_2804 (B.F a d) ^ 2 =
      A ^ 2 * aux_sym_197 η + 2 * A * b * (aux_sym_231 η l - lo η l) + b ^ 2 * ((aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← aux_sym_2604, B.aux_eq_lem_7142 ha ha hd, ← aux_lem_13353 B hm h _ A b e]
  simp only [sq]

theorem dist_le_lem_59 {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * aux_sym_6937 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(aux_sym_197 η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * aux_sym_197 η := by
    rw [dist_eq_lem_139 B ha ha' hd, ← h.integral_eq_lem_21.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrable_lem_59 (η := η) (l := l) B 0 (c ^ 2))
      ((aux_mem_lem_1392 B).mono fun μ hμ => ?_)
    dsimp only
    rw [← aux_eq_lem_6965, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def aux_decl_1019 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def aux_decl_992 (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem aux_lem_5305 (hγ : aux_sym_5666 p γ) (k : ℕ) : aux_sym_5666 p (aux_decl_1019 k γ) :=
  ((aux_sym_5666.const (k : ℝ≥0)).mul hγ).aux_sym_60 measurable_real_toNNReal

theorem aux_lem_11750 (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (aux_decl_992 γ) :=
  aux_sym_5666.aux_decl_6.aux_decl_155 (hγ.1 (measurableSet_singleton 0).compl)

theorem aux_eq_zero_lem_204 (h : γ μ = 0) : aux_decl_1019 k γ μ = 0 ∧ aux_decl_992 γ μ = 0 := by
  simp [aux_decl_1019, aux_decl_992, h]

theorem aux_eq_lem_14235 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (aux_decl_1019 k γ μ : ℝ) = k * γ μ - μ ∧ (aux_decl_992 γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [aux_decl_1019, NNReal.coe_sub le, h0.le], by simp [aux_decl_992, hγ, h0.le]⟩

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
