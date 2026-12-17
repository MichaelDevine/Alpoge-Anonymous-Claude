module

public import Proofs.Measure.MeasureGaloisNumberField138

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5298

theorem sqrt_le_lem_45 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    AuxStruct101.x ^ a ≤ R.Z ∧
      AuxStruct101.x ^ (-A) * Real.sqrt AuxStruct101.N + AuxStruct101.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * AuxStruct101.x ^ (-12 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨1, fun AuxStruct101 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := hx
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have ha := R.fld_404
  have hA := R.aux_sym_10029
  have aux_sym_1386 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
  have hP0 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_step_52480 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.alg_hom_card_fld
    nlinarith
  have aux_sym_5944 := R.aux_sym_5516
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans h_step_52480, ?_⟩
  have hN : (AuxStruct101.N : ℝ) ≤ AuxStruct101.x * AuxStruct101.I := by
    have h1 : (Finset.univ : Finset (Fin AuxStruct101.N)).card =
        ∑ b : Fin AuxStruct101.I, (Finset.univ.filter fun ν => AuxStruct101.aux_sym_7739 ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin AuxStruct101.I, ((Finset.univ.filter fun ν => AuxStruct101.aux_sym_7739 ν = b).card : ℝ)
        ≤ ∑ _b : Fin AuxStruct101.I, AuxStruct101.x := Finset.sum_le_sum fun b _ => AuxStruct101.finset_card_fld b
      _ = AuxStruct101.x * AuxStruct101.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt AuxStruct101.N ≤ Real.sqrt (AuxStruct101.x * AuxStruct101.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (AuxStruct101.x * AuxStruct101.I) with hs
  set t := Real.sqrt (AuxStruct101.N : ℝ) with ht
  have aux_sym_9449 : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_step_36891 : t * t = AuxStruct101.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ AuxStruct101.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : AuxStruct101.x ^ (-A) ≤ AuxStruct101.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : AuxStruct101.x ^ (-A) * t ≤ AuxStruct101.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN aux_sym_9449 hxm
  have hT' := R.sc'.aux_sym_5686
  have h_step_41466 : 0 < R.sc'.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ R.sc'.T := by linarith
  have h_step_14040 : aux_sym_10075 ≠ 0 := by
    rintro rfl
    rw [R.fld_380, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.fld_380]
    exact le_self_pow₀ (by linarith) h_step_14040
  have h_step_13827 : 0 < R.Z := by linarith
  have h_step_4331 : 0 < R.Z ^ 2 := pow_pos h_step_13827 2
  have h_step_14050 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos h_step_41466 _) h_step_4331]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 R.fld_1098
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ h_step_13827.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos h_step_41466 _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.aux_sym_2847 := by rw [one_mul]; exact h4
  have h_step_55367 := AuxStruct101.aux_sym_9794
  have h_step_38481 : 1 ≤ AuxStruct101.x ^ a := Real.one_le_rpow hx1 ha
  have aux_sym_2116 : t ≤ 2 * AuxStruct101.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have h_step_2030 : 2 * AuxStruct101.x ^ a ≤ AuxStruct101.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : AuxStruct101.x ^ (-12 : ℝ) * AuxStruct101.x ^ (4 * (a + 30)) = AuxStruct101.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : AuxStruct101.x ^ a ≤ AuxStruct101.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * AuxStruct101.x ^ a ≤ 100 * AuxStruct101.x ^ (4 * (a + 30) - 12) := by linarith
      _ = AuxStruct101.x ^ (-12 : ℝ) * (100 * AuxStruct101.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ AuxStruct101.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (AuxStruct101.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ AuxStruct101.x ^ (-12 : ℝ) * s := by
    calc (AuxStruct101.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ AuxStruct101.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left h_step_14050 (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [h_step_36891]; ring
      _ ≤ s * (AuxStruct101.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (aux_sym_2116.trans h_step_2030) aux_sym_9449 hs0) h_step_4331.le
      _ = AuxStruct101.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ h_step_4331.ne']; ring
  linarith

end AuxNs5298

end aux_sym_10207
