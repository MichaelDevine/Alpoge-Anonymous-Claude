module
public import Proofs.Galois.GaloisNumberFieldAlgHomDefs4
public import Proofs.Galois.GaloisNumberFieldAlgHom39

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem log_card_le_lem_119 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (h_step_36673 : NumberField.house (π : L) ≤ sc.T) (hW : w.aux_sym_9065 ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (aux_sym_8728 w.D (ST.h * ST.D α))) ≤ ST.aux_sym_5316.T) ∧
      ∀ α (x : aux_sym_8728 w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * finsetDef_86 (w.aux_decl_33 aux_sym_5829) (-(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_26069 : 0 < sc.T ^ 40 := pow_pos aux_sym_4786 40
  have h_step_6343 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_step_26069.le
  have h_step_14497 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_step_26069.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.fld_2143
  have aux_sym_8602 : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos aux_sym_4786 41) hh
  have hb : AuxNs2825 (w.aux_decl_33 aux_sym_5829) w.aux_sym_9065 := w.fld_2853.of_galois_number_field_lem_11 aux_sym_5829
  have hc1 : 1 ≤ w.aux_sym_9065 := hb.one_le
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := hb.card_le
  have h_step_8279 : w.aux_sym_9065 ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have h_step_14040 : w.aux_sym_9065 ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) h_step_8279
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc h_step_14040
  have h_step_53698 : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ aux_sym_8602]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := h_step_14497.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh h_step_6343
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ aux_sym_9572
  have h_step_22870 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ aux_sym_9572
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h_step_17156 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_17156
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (aux_sym_8728 w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [aux_sym_8728, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.fld_1516.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) h_step_22870 zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.fld_813 α
    have aux_sym_5417 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : finsetDef_86 (w.aux_decl_33 aux_sym_5829) (-(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x)) = finsetDef_86 (w.aux_decl_33 aux_sym_5829) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) := by
      simp only [finsetDef_86, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.number_field_le_lem_8 π (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x)
    have hiv : (finsetDef_86 (w.aux_decl_33 aux_sym_5829) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (aux_lt_lem_1163 (w.aux_decl_33 aux_sym_5829) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.aux_sym_9065 ^ 3 := pow_nonneg hc0 3
    have h_step_31123 : 0 ≤ w.aux_sym_9065 ^ 3 * sc.T := mul_nonneg hc3 aux_sym_4786.le
    have hA : w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * (finsetDef_86 (w.aux_decl_33 aux_sym_5829) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) : ℝ) ≤
        w.aux_sym_9065 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_36673 hc3) hiv (Nat.cast_nonneg _) h_step_31123
    have aux_sym_9278 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (finsetDef_86 (w.aux_decl_33 aux_sym_5829) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.aux_sym_9065 ^ 3 * NumberField.house (π : L) *
            (finsetDef_86 (w.aux_decl_33 aux_sym_5829) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.aux_sym_9065 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.aux_sym_9065 * (w.aux_sym_9065 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg h_step_31123 hX)
      _ = w.aux_sym_9065 ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_8279 aux_sym_4786.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, h_step_14497]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.fld_813 α) (by positivity)

end aux_sym_9833.Field.AuxNs305
