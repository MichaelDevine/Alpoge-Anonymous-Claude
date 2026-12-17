module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureGaloisNumberFieldIff
public import Proofs.Finset.LogFinsetLe2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe40

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919.MeasureGaloisNs32

theorem log_le_lem_475 (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have h_step_28230 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have aux_sym_5417 : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left aux_sym_5417 hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem alg_hom_le_lem_38 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (bi : Fin AuxStruct101.I × Fin R.aux_decl_444) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := AuxStruct101.fld_337; AuxStruct101.w.AuxStruct96 R.sc'.ω τ AuxStruct101.q AuxStruct101.sc.n (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi)) τ)
        (AuxStruct101.x ^ ((a + 12) * cH)) (AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79))) (AuxStruct101.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (AuxStruct101.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxNs3919.MeasureGaloisNs143.exp_le_lem_97 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, h_step_43458, hx₂⟩ := log_le_lem_475 (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun AuxStruct101 R hx bi τ => ?_⟩
  haveI := AuxStruct101.fld_337
  obtain ⟨g, h_step_25297, h_step_11892, h_step_18697, hgexp, h_step_7894⟩ := hx₁ AuxStruct101 R ((le_max_left _ _).trans hx) bi
  have ha₀ : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
  rw [ha₀] at h_step_25297 h_step_11892
  have hxx : x₂ ≤ AuxStruct101.x := (le_max_right _ _).trans hx
  have h_step_28230 : 4 ≤ AuxStruct101.x := h_step_43458.trans hxx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have ha := R.fld_404
  have hS := AuxStruct101.aux_sym_4392
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = AuxStruct101.x ^ (a + 12) := ⟨_, rfl⟩
  have h_step_14262 : AuxStruct101.x ≤ T := by
    rw [hT]
    calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ AuxStruct101.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : AuxStruct101.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have aux_sym_9572 : 1 ≤ T := hx1.trans h_step_14262
  have h_step_49552 : 100 ≤ T := by
    have : (100 : ℝ) ≤ AuxStruct101.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ AuxStruct101.x ^ 12 := pow_le_pow_left₀ (by norm_num) h_step_28230 12
    linarith
  have h_step_53569 : 2 * AuxStruct101.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ AuxStruct101.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ AuxStruct101.x ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_28230 10
    have : 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ (12 : ℕ) :=
      calc 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 10 * AuxStruct101.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = AuxStruct101.x ^ 12 := by ring
    linarith
  have h_step_17555 : ∀ k : ℕ, AuxStruct101.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have h_step_44386 : AuxStruct101.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, h_step_17555]
  have h_step_31928 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have h_step_30075 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_11828 : T ^ cH * AuxStruct101.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← h_step_17555 cH, ← Real.rpow_add hx0]
    exact R.fld_986
  have h_step_23563 : 1 ≤ AuxStruct101.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_32565 : 1 ≤ T ^ cH := one_le_pow₀ aux_sym_9572
  have h_step_5398 : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one h_step_32565) h_step_23563) h_step_11828
  have h_step_24761 : T ≤ T ^ cH := le_self_pow₀ aux_sym_9572 (Nat.one_le_iff_ne_zero.mp R.fld_471)
  have hxq : AuxStruct101.x ≤ R.q₀ := h_step_14262.trans (h_step_24761.trans h_step_5398)
  have h_step_25079 : T ≤ AuxStruct101.sc.T := by
    have hp : T ^ (cH + 1) ≤ AuxStruct101.sc.T := by rw [hT]; exact R.fld_2604
    exact (le_self_pow₀ aux_sym_9572 (Nat.succ_ne_zero cH)).trans hp
  have h_step_54245 := AuxStruct101.sc.aux_sym_5686
  have hc : cH ≤ c := R.fld_2797
  have h_step_23650 : 1 ≤ AuxStruct101.h := le_trans (one_le_pow₀ (by linarith)) hS.fld_2143
  have aux_sym_1266 : 1 ≤ R.Z := by linarith [R.aux_sym_5516]
  have h_step_4945 : R.Z ≤ AuxStruct101.h := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) R.fld_2191
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_51894 : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ h_step_30075 (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_49283 : T ^ cH ≤ g.β := by
    refine le_trans ?_ h_step_25297
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h_step_5398 (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_step_30075 (by norm_num)
      _ ≤ R.Z := h_step_51894
      _ ≤ AuxStruct101.h := h_step_4945
      _ ≤ AuxStruct101.h * AuxStruct101.x := le_mul_of_one_le_right (by linarith) hx1
  have h_step_51269 : g.β ≤ AuxStruct101.h := h_step_11892.trans (by
    rw [div_le_iff₀ h_step_31928]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have h_step_45884 : g.β * T ≤ AuxStruct101.h * AuxStruct101.sc.T := mul_le_mul h_step_51269 h_step_25079 (by linarith) (by linarith)
  have aux_sym_5406 : (g.β * T) ^ cH ≤ (AuxStruct101.h * AuxStruct101.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.fld_2271.le (by linarith)) h_step_45884 cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_23650 (by linarith)) hc)
  have h_step_29305 : T ^ cH ≤ AuxStruct101.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) h_step_25079 cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (AuxStruct101.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one h_step_32565) h_step_29305
  have aux_sym_10160 : AuxStruct101.w.aux_sym_9065 ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.aux_sym_5715]
  have hY := aux_sym_9833.AuxNs617.aux_le_lem_2013 AuxStruct101.sc
  have hn : (AuxStruct101.sc.n : ℝ) < AuxStruct101.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have h_step_39010 : 0 ≤ Real.log AuxStruct101.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have h_step_44688 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have h_step_22886 : Real.log AuxStruct101.sc.Y ≤ max B 0 * Real.log AuxStruct101.x :=
    hS.log_fld_51.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_44688)
  have hn1 : ((AuxStruct101.sc.n : ℝ) + 1) * Real.log AuxStruct101.sc.Y ≤ AuxStruct101.x ^ 2 :=
    (mul_le_mul (by linarith) h_step_22886 h_step_39010 (by linarith)).trans (hx₂ _ hxx)
  have h_step_56121 : (AuxStruct101.sc.n : ℝ) * Real.log AuxStruct101.sc.Y ≤ T := by
    have e : ((AuxStruct101.sc.n : ℝ) + 1) * Real.log AuxStruct101.sc.Y = AuxStruct101.sc.n * Real.log AuxStruct101.sc.Y + Real.log AuxStruct101.sc.Y := by ring
    nlinarith [sq_nonneg AuxStruct101.x]
  have aux_sym_2439 : (0 : ℝ) < AuxStruct101.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne AuxStruct101.q)
  have h_step_29079 : AuxStruct101.sc.Y ^ (AuxStruct101.sc.n + 1) ≤ AuxStruct101.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) aux_sym_2439, Real.log_pow]
    push_cast
    linarith [AuxStruct101.log_fld_26]
  have h_step_48613 : (g.β * T) ^ cH ≤ AuxStruct101.sc.Y := (aux_sym_5406.trans hS.aux_sym_4805).trans hY.1
  have h_step_9267 : AuxStruct101.sc.Y ^ AuxStruct101.sc.n * (g.β * T) ^ cH ≤ AuxStruct101.q :=
    calc AuxStruct101.sc.Y ^ AuxStruct101.sc.n * (g.β * T) ^ cH ≤ AuxStruct101.sc.Y ^ AuxStruct101.sc.n * AuxStruct101.sc.Y :=
          mul_le_mul_of_nonneg_left h_step_48613 (pow_nonneg (by linarith [hY.2]) _)
      _ = AuxStruct101.sc.Y ^ (AuxStruct101.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ AuxStruct101.q := h_step_29079
  have h_step_43747 : (AuxStruct101.q : ℝ) ≤ Real.exp T :=
    calc (AuxStruct101.q : ℝ) = Real.exp (Real.log AuxStruct101.q) := (Real.exp_log aux_sym_2439).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (AuxStruct101.aux_sym_1894.trans h_step_53569)
  let sc₁ := AuxStruct101.sc.auxDef_7188 T h_step_56121 h_step_49552 h_step_25079
  have hW : AuxStruct101.w.AuxNs5751 cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), h_step_49283, aux_sym_5406.trans hS.aux_sym_4805, aux_sym_5406.trans hS.fld_1990, hS.fld_1650,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.aux_sym_3345⟩,
      aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.mono AuxStruct101.w hinv hS.fld_916, aux_sym_10160⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact h_step_18697
  obtain ⟨ζ⟩ := R.aux_sym_1041 τ sc₁ g hW (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi)) τ) AuxStruct101.q (h_step_7894 τ).1 (h_step_7894 τ).2.1 (h_step_7894 τ).2.2
    h_step_9267 h_step_43747
  have h_step_44204 : 100 ≤ R.sc'.T := R.sc'.aux_sym_5686
  have h_step_21873 : 0 < R.sc'.T := by linarith
  have h_step_14040 : 1 ≤ aux_sym_10075 := by
    rcases Nat.eq_zero_or_pos aux_sym_10075 with h0 | h0
    · have h1 : R.Z ^ aux_sym_10075 = 1 := by
        rw [show R.Z ^ aux_sym_10075 = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.fld_380]
    · exact h0
  have h_step_36643 : R.Z ≤ R.sc'.T := by
    rw [R.fld_380]
    exact le_self_pow₀ aux_sym_1266 (by omega)
  have aux_sym_7719 : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos h_step_21873 4) (pow_le_pow_right₀ (by linarith) R.fld_1098)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have aux_sym_8036 : R.sc'.T ≠ 0 := h_step_21873.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.fld_2523
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.aux_sym_1729.le h_step_21873.le) (div_le_div_of_nonneg_right aux_sym_7719 h_step_21873.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have h_step_53901 : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (h_step_24761.trans h_step_5398) 10).trans (h_step_51894.trans h_step_36643)
  have h_step_34892 : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) h_step_53901 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) h_step_34892)
  have hxe : AuxStruct101.x ^ (-(10 * a + 79)) * AuxStruct101.x ^ (10 * (a + 8)) = AuxStruct101.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (AuxStruct101.h * AuxStruct101.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right h_step_11892 (pow_nonneg (by linarith) _)
      _ ≤ AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h_step_31928]
          calc AuxStruct101.h * AuxStruct101.x * T ^ cH
              = AuxStruct101.h * (AuxStruct101.x ^ (-(10 * a + 79)) * (T ^ cH * AuxStruct101.x ^ (10 * (a + 8)))) := by
                rw [show AuxStruct101.x ^ (-(10 * a + 79)) * (T ^ cH * AuxStruct101.x ^ (10 * (a + 8))) =
                  T ^ cH * (AuxStruct101.x ^ (-(10 * a + 79)) * AuxStruct101.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ AuxStruct101.h * (AuxStruct101.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h_step_11828 (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.fld_1394]
  obtain ⟨ζ', -⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono AuxStruct101.w ζ (h_step_17555 cH).ge hB h_step_44386.ge hτ h_step_44386.ge
  exact ⟨ζ'⟩

end AuxNs3919.MeasureGaloisNs32

end aux_sym_10207
