import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

namespace Arithmetic2.AllDegreesForm
open NumberField

theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem core_arithmetic_mem_lem_792 {F : Type} [Field F] [NumberField F] {T : WittSubspaceNs848} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (matrix_eq_zero_lem_168 : 0 < J) (hV : LogStruct30 T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, logNorm (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have h_eq_hyp_2866 := (hV.norm_lt_of_prime_lem r hr f hf).2
  have h_le_hyp_7494 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left matrix_eq_zero_lem_168.le (by linarith)
  have h0 := log_ne_zero_lem_22 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 matrix_eq_zero_lem_168.le, (div_le_one matrix_eq_zero_lem_168).2 (by linarith)⟩

end Arithmetic2.AllDegreesForm
