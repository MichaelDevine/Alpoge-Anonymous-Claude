module
public import Proofs.Finset.ExpLogNnreal12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem AuxStruct286.aux_sym_7105 (sc : AuxStruct286) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.aux_sym_7409
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.aux_sym_7862 P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace AuxNs1641

theorem AuxNs1035.mono {L : AuxNs1641} {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} {t : AuxStruct14 g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.AuxNs1035 c' sc g t G₀ e₀ ε₀) : L.AuxNs1035 c sc g t G₀ e₀ ε₀ := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_5406 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  obtain ⟨⟨he, hτ⟩, hK, aux_sym_4200, hβ, hlo, hΛ, hfl, h_step_12496, hY⟩ := h.aux_sym_7415
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have h_step_45884 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_23672 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_45884 hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
  refine { h with
    aux_sym_7415 := ⟨⟨le_trans he hinv, hτ⟩, hK, aux_sym_4200, le_trans aux_sym_5406 hβ, le_trans h_step_23672 hlo, le_trans h_step_23672 hΛ, hfl,
      ?_, hY⟩
    fld_2973 := le_trans aux_sym_5406 h.fld_2973
    aux_sym_7128 := le_trans (mul_le_mul_of_nonneg_left h_step_23672 (pow_nonneg sc.aux_sym_7105 _)) h.aux_sym_7128 }
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_12496 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end AuxNs1641
end aux_sym_9833
