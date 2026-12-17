module
public import Proofs.Galois.GaloisNumberFieldAlgHom44
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.Finset.NnrealFinsetLe2
public import Proofs.General.LogLe78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace aux_sym_9833.Field.GaloisNumberFieldNs40

theorem aux_le_lem_6165 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := aux_sym_9833.log_le_lem_185 h0
  have hb := aux_sym_9833.log_le_lem_357 (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem aux_le_lem_5282 {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (h_step_14262 : x * T ≤ u ^ 2) : aux_sym_9833.aux_sym_2300 x T ≤ 2 * u := by
  unfold aux_sym_9833.aux_sym_2300
  have hb := aux_le_lem_6165 h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end aux_sym_9833.Field.GaloisNumberFieldNs40

namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1035.of_alg_hom_lem_2 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065} {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286}
    {g : aux_sym_6503} {p₀ : aux_sym_360 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.AuxNs1035 w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_5406 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h.aux_sym_7415.1.2.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_23672 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_45884 hcc
  exact { h with
    aux_sym_7415 := ⟨aux_sym_9833.AuxNs1240.mono hcc h.aux_sym_7415.1, aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5751.aux_lem_21635 w h.aux_sym_7415.2 aux_sym_9572 hcc⟩
    fld_2973 := le_trans aux_sym_5406 h.fld_2973
    aux_sym_7128 := le_trans (mul_le_mul_of_nonneg_left h_step_23672 (pow_nonneg sc.aux_sym_7105 _)) h.aux_sym_7128 }

end aux_sym_9833.Field.AuxNs6046
