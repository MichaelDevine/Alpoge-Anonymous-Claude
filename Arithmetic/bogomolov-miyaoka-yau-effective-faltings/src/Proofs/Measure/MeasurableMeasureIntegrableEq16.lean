module

public import Proofs.Measure.MeasureIntegrableIntegralEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1557
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {η l : ℝ}

theorem aux_eq_lem_8295 {μ : ℝ} (hμ : μ ∈ aux_sym_3054 η l) : aux_sym_6937 η l μ = 1 := Set.indicator_of_mem hμ _
theorem aux_eq_zero_lem_2121 {μ : ℝ} (hμ : μ ∉ aux_sym_3054 η l) : aux_sym_6937 η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem aux_sym_10720 (h : aux_sym_5591 p η l) : 0 < lo η l := mul_pos (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_2271])
omit [Fact p.Prime] in
theorem aux_sym_7786 (h : aux_sym_5591 p η l) : aux_sym_231 η l = lo η l * Real.exp (aux_sym_197 η) := by
  have : 0 < 1 - η / 4 := by linarith [h.aux_sym_2271]
  rw [aux_sym_197, Real.exp_log (div_pos (by linarith [h.aux_sym_5940]) this), aux_sym_231, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : AuxNs857 p M) (hm : B.m = measureEnnrealDef p) (h : aux_sym_5591 p η l) {d : auxDef_270 p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : aux_sym_5666 p a) (ha' : aux_sym_5666 p a')
private theorem aux_mem_lem_1392 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.aux_eq_zero_lem_292
private theorem integrable_lem_59 (n : ℕ) : Integrable (fun μ => μ ^ n * (aux_sym_6937 η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (aux_sym_9561 (p := p) η l).1))) ?_
  filter_upwards [aux_mem_lem_1392 B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ aux_sym_3054 η l
  · simpa [aux_eq_lem_8295 hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [aux_eq_zero_lem_2121 hw]
include hm h hd ha ha'
theorem dist_lem_12 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * aux_sym_6937 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * aux_sym_197 η + 2 * A * b * (aux_sym_231 η l - lo η l) + b ^ 2 * ((aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.integral_eq_lem_21
  have n₀ : Integrable (fun μ => (aux_sym_6937 η l μ : ℝ)) B.m := by simpa using integrable_lem_59 (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (aux_sym_6937 η l μ : ℝ)) B.m := by simpa using integrable_lem_59 (η := η) (l := l) B 1
  rw [dist_eq_lem_139 B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_lem_59 B 2).const_mul _))
  filter_upwards [aux_mem_lem_1392 B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ aux_sym_3054 η l
  · rw [aux_eq_lem_8295 hw, NNReal.coe_one]
    ring
  · simp [aux_eq_zero_lem_2121 hw]
omit ha' in
theorem aux_lem_6493 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * aux_sym_6937 η l μ) :
    aux_sym_2804 (B.F a d) ^ 2 = A ^ 2 * aux_sym_197 η + 2 * A * b * (aux_sym_231 η l - lo η l) + b ^ 2 * ((aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [aux_sym_2804, ← aux_sym_7334 B hd]
  exact dist_lem_12 B hm h hd ha aux_lem_25878 A b fun μ hμ => by simpa using e μ hμ
theorem dist_le_lem_59 {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * aux_sym_6937 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(aux_sym_197 η) := by
  have n₀ : Integrable (fun μ => (aux_sym_6937 η l μ : ℝ)) B.m := by simpa using integrable_lem_59 (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_eq_lem_139 B ha ha' hd, ← h.integral_eq_lem_21.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [aux_mem_lem_1392 B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ aux_sym_3054 η l
  · simp [aux_eq_lem_8295 hw]
  · simp [aux_eq_zero_lem_2121 hw]
end Dist

def aux_decl_1019 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def aux_decl_992 (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem aux_lem_5305 (hγ : aux_sym_5666 p γ) (k : ℕ) : aux_sym_5666 p (aux_decl_1019 k γ) := (hγ.smul k).aux_sym_60 measurable_real_toNNReal
theorem aux_lem_11750 (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (aux_decl_992 γ) :=
  aux_sym_5666.aux_decl_6.aux_decl_155 (hγ.1 (measurableSet_singleton 0).compl)
theorem aux_eq_zero_lem_204 (h : γ μ = 0) : aux_decl_1019 k γ μ = 0 ∧ aux_decl_992 γ μ = 0 := by simp [aux_decl_1019, aux_decl_992, h]
theorem aux_eq_lem_14235 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (aux_decl_1019 k γ μ : ℝ) = k * γ μ - μ ∧ (aux_decl_992 γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [aux_decl_1019, NNReal.coe_sub le, aux_decl_992, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end aux_sym_4249.aux_sym_1256.AuxNs1557
