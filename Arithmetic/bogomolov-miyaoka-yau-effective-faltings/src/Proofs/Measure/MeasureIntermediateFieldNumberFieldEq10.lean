import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs6905

theorem number_field_eq_of_finrank_lem (F : Type) [Field F] [NumberField F] (h : finrank ℚ F = 1) :
    NumberField.discr F = 1 := by
  have hb : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let f : ℚ ≃ₐ[ℚ] F :=
    ((Algebra.botEquiv ℚ F).symm.trans (Subalgebra.equivOfEq _ _ hb)).trans Subalgebra.topEquiv
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ f, Rat.numberField_discr]

theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

theorem log_le_lem_70 (u : ℚ) (n : ℕ) (hn : 0 < n) :
    logHeight₁ u - 2 * Real.log 2 - logHeight₁ (3 : ℚ) ≤
      logHeight₁ ((u - 3) ^ n + 1) := by
  have hw : totalWeight ℚ = 1 := by rw [totalWeight_eq_finrank, Module.finrank_self]
  have h1 := logHeight₁_add_le (u - 3) (3 : ℚ)
  have h2 := logHeight₁_sub_le ((u - 3) ^ n + 1) (1 : ℚ)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel_right, logHeight₁_pow, logHeight₁_one] at h2
  rw [hw] at h1 h2
  have h0 := zero_le_logHeight₁ (u - 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h1 h2
  nlinarith

theorem aux_lem_10016 (u : ℚ) (n : ℕ) (h : IsSquare u.den) :
    IsSquare ((u - 3) ^ n + 1).den := by
  have : ((u - 3) ^ n + 1).den = u.den ^ n := by
    rw [show ((u - 3) ^ n + 1 : ℚ) = (u - 3) ^ n + ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_pow, Rat.sub_ofNat_den]
  rw [this]
  exact h.pow n

end AuxNs6905

theorem aux_lem_8232 : auxDef_5307 := by
  intro hb h_step_53698 g r hg hr β hβ α B hF
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨s, hs⟩ := h_step_53698 n r α β B hn hF
  set β' := max β 0 with hβ'
  have h_step_45296 : β' < 1 := max_lt hβ one_pos
  have h_step_28917 : 0 ≤ β' := le_max_right _ _
  set T := (2 * |s| + 2) / (1 - β') with hT
  have aux_sym_4786 : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  obtain ⟨⟨u, v, aux_sym_6589, huv, hsq, hM⟩, -⟩ :=
    hb.fld_1304 (T + 1 + 2 * Real.log 2 + logHeight₁ (3 : ℚ))
  set z : ℚ := (u - 3) ^ n + 1 with hz
  have h_step_8231 : T + 1 ≤ logHeight₁ z := by
    have := AuxNs6905.log_le_lem_70 u n hn
    linarith
  have h_step_18726 : z ≠ 0 := by
    intro h0
    rw [h0, logHeight₁_zero] at h_step_8231
    linarith
  obtain ⟨F, _, _, θ, hθ, hgen, aux_sym_8921, h_step_43670⟩ := hb.aux_sym_10833 z 2 two_pos
  have h_step_54337 : θ ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hθ
    exact h_step_18726 (by exact_mod_cast hθ.symm)
  have key := hs F (u : F) (v : F) θ (aux_sym_8921.trans hr) (by exact_mod_cast aux_sym_6589) h_step_54337
    (by exact_mod_cast congrArg (fun q : ℚ => (q : F)) huv)
    (by rw [hθ, hz]; simp [aux_decl_107, map_ofNat])
  have hd := AuxNs6905.log_le_lem_509 F
  have h_step_2030 : logHeight₁ θ ≤ β' * Real.log |(NumberField.discr F : ℝ)| + s :=
    key.trans (by gcongr; exact le_max_left _ _)
  have hTm : T * (1 - β') = 2 * |s| + 2 := div_mul_cancel₀ _ (by linarith)
  have hs1 : s ≤ |s| := le_abs_self s
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases (show finrank ℚ F = 1 ∨ finrank ℚ F = 2 by omega) with h1 | h2
  · rw [AuxNs6905.number_field_eq_of_finrank_lem F h1] at h_step_2030
    rw [h1] at h_step_43670
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add] at h_step_2030
    push_cast at h_step_43670
    nlinarith
  · have hq := hb.aux_sym_577 F θ z hgen hθ (AuxNs6905.aux_lem_10016 u n hsq) h2
    rw [h2] at h_step_43670
    push_cast at h_step_43670
    have h3 : β' * Real.log |(NumberField.discr F : ℝ)| ≤ β' * (logHeight₁ z + 2) :=
      mul_le_mul_of_nonneg_left hq h_step_28917
    have h4 : (1 - β') * (T + 1) ≤ (1 - β') * logHeight₁ z :=
      mul_le_mul_of_nonneg_left h_step_8231 (by linarith)
    nlinarith [abs_nonneg s]

end aux_sym_5167.aux_sym_7962.AuxNs1254
