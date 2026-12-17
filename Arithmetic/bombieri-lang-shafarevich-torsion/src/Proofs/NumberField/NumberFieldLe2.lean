import Proofs.WittVector.WittNumberFieldMatrix3

namespace aux_sym_5167.aux_sym_10058
open NumberField

theorem aux_le_lem_7951 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem mem_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] {T : AuxNs4834} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (aux_sym_5952 : 0 < J) (hV : LogStruct6 T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, aux_sym_4393 (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have h_step_16521 := (hV.aux_sym_734 r hr f hf).2
  have h_step_26793 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left aux_sym_5952.le (by linarith)
  have h0 := aux_le_lem_7951 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 aux_sym_5952.le, (div_le_one aux_sym_5952).2 (by linarith)⟩

end aux_sym_5167.aux_sym_10058
