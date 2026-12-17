module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Galois.GaloisNumberFieldLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9610 (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503),
    w.AuxNs3444 c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : AuxStruct286, auxDef_13731 w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := le_of_galois_number_field_lem L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, h_step_37521, h_step_30055, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have h_step_44204 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.aux_sym_5686]
  have h_step_38154 : 0 < sc'.T := by linarith
  have aux_sym_5406 : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ h_step_44204 h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (aux_sym_5406 h)
  have h_step_20820 : 0 ≤ sc'.G := by linarith [sc'.aux_sym_10381]
  have h_step_37769 : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩, h_step_49311, aux_sym_10160⟩ :=
    AuxNs1686.AuxNs5751.aux_lem_21635 w hR'.2 h_step_44204 (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, h_step_27655, -⟩⟩ := hR.1
  let sc₂ : AuxStruct286 :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      aux_sym_1729 := by positivity
      aux_sym_2272 := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      fld_2523 := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := h_step_30055
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      fld_1990 := by
        refine le_trans ?_ sc'.fld_1990
        refine pow_le_pow_left₀ (div_nonneg h_step_20820 (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left h_step_20820 sc'.aux_sym_1729 (he ▸ hinv (by omega)) }
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_46413 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_8625 : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos h_step_41466).trans (by linarith)
  have h_step_6479 := g.fld_2681
  have h_step_45079 := g.fld_1681
  have h_step_11120 : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ h_step_41466 h_step_6479).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg h_step_46413 h_step_6479.le)
  have aux_sym_2075 : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul h_step_8625 h_step_11120 (inv_nonneg.2 h_step_6479.le) h_step_41466.le
  have h_step_23840 : ((logDef_70 g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [logDef_70]
  have h_step_54424 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_32405 : ((logDef_70 g sc.T).K : ℝ) ≤ sc'.T := by
    rw [h_step_23840, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have h_step_32132 : Real.exp ((logDef_70 g sc.T).K * (logDef_70 g sc.T).η) ≤ sc'.T := by
    have aux_sym_600 : (logDef_70 g sc.T).η = g.η := rfl
    rw [h_step_23840, aux_sym_600, hT, add_mul, Real.exp_add]
    have h_step_11881 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le h_step_6479.le
      rwa [add_mul, div_mul_cancel₀ _ h_step_6479.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 h_step_11881
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log h_step_41466]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul h_step_27655 hE (Real.exp_pos _).le h_step_41466.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := h_step_54424
  have h_step_36139 : aux_sym_4585 c₂ sc₂ (logDef_70 g sc.T) sc₂.T := ⟨h_step_32405, h_step_32132, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ h_step_44204).trans h_step_37769
  have h_step_45884 : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le h_step_10953 h_step_44204
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, h_step_37521, h_step_30055.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (aux_sym_5406 (by omega)) h_step_41509).trans hG,
    (pow_le_pow_right₀ h_step_45884 (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, h_step_37521⟩, h_step_36139⟩, h_step_36139, h_step_49311, aux_sym_10160⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869
