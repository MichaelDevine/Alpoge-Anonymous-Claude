module

public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.Measure.MeasureGaloisNumberFieldEq135

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs71
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem card_le_of_number_field_lem_3 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) {π : 𝓞 L}
    (h_step_36673 : NumberField.house (π : L) ≤ sc.T) (hW : w.aux_sym_9065 ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : aux_sym_8728 w.D (ST.D α * ST.h ^ 2), finsetDef_86 (w.aux_decl_33 aux_sym_5829) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.aux_sym_2186 α + (ST.aux_sym_2186 α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.aux_sym_2186 α : ℝ) with h_step_6651
  set qq : ℝ := (q α : ℝ) with h_step_55426
  set c : ℝ := w.aux_sym_9065 with hc
  set X : ℝ := c * T * c * d * Q with hX
  have h_step_49417 : 100 ≤ c := w.fld_2853.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.fld_2853.aux_sym_2988
  have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
  have h_step_25428 : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_step_8279 : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_step_14040 : c ≤ T := h_step_25428.trans hW
  have aux_sym_9572 : 1 ≤ T := hc1.trans h_step_14040
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_8187 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_step_23455 : 0 ≤ U := Nat.cast_nonneg _
  have h_step_32833 : 0 < qq := by rw [h_step_55426]; exact_mod_cast NeZero.pos (q α)
  have h_step_26069 : 0 < T ^ 40 := pow_pos aux_sym_4786 40
  have h_step_50661 : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.fld_524 α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 h_step_23455)
    have h2 := mul_le_mul_of_nonneg_right h1 h_step_26069.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have h_step_41186 : U * T ^ 41 ≤ qq := ST.fld_2897 α
  have h_step_54353 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have h_step_49610 := w.number_field_card_le_lem aux_sym_5829 x
    have h_step_6378 : NumberField.house (((π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x : 𝓞 L)) : L) = (π : L) * ((aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul h_step_36673 h_step_49610 (NumberField.house_nonneg _) aux_sym_4786.le
    unfold finsetDef_86
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.fld_2853.house aux_sym_5829 (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x)).1 j
    have hle : ((((w.aux_decl_33 aux_sym_5829).repr (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.aux_decl_33 aux_sym_5829).repr (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left h_step_6378 hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one h_step_54353).le
    have h_step_17515 : 0 < U := by nlinarith [pow_pos aux_sym_4786 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have h_step_53387 : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have h_step_4604 : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) h_step_4604
      have h_step_45271 : c ^ 4 ≤ T := h_step_8279.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this h_step_26069.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_53387 (by positivity)) h_step_26069.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have aux_sym_7858 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have h_step_28859 : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right h_step_45271 (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right h_step_28859 (by positivity : (0:ℝ) ≤ Q)]
      have aux_sym_755 : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have h_step_42378 : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) h_step_8187
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans h_step_14040) h_step_23455) h_step_26069.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ h_step_17515, ← div_eq_inv_mul, le_div_iff₀ h_step_26069]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ h_step_32833, ← div_eq_inv_mul, le_div_iff₀ h_step_26069]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr h_step_26069.le
    rw [mul_add]
    linarith

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs71
