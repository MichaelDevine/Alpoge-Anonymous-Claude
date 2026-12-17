module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5
public import Proofs.NumberField.NumberFieldIdealExpLe
public import Proofs.NumberField.NumberFieldPlacePolyEq2
public import Proofs.NumberField.NumberFieldFinrankIdealEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero7

@[expose] public section

namespace AuxNs3019

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_4310 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem exp_le_of_finset_lem_3 {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : AuxNs6262 S m z) {v : HeightOneSpectrum (𝓞 F)} (aux_sym_6589 : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v aux_sym_6589
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra aux_sym_1561
    rw [not_lt] at aux_sym_1561
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' aux_sym_1561 m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem aux_lem_24429 : auxDef_9393 := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have aux_sym_6035 : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have h_step_12211 : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) aux_sym_6035
  have h_step_26295 : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one aux_sym_6035, hδ]
    ring
  have h_step_28908 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← h_step_26295, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) aux_sym_6035 this
  have h_step_44047 : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ aux_sym_6035]
    ring
  set T := S ∪ finsetDef_122 δ with hT
  have h_step_29792 : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v aux_sym_6589
    simp only [hT, Finset.mem_union, not_or] at aux_sym_6589
    by_contra h
    exact aux_sym_6589.2 ((aux_iff_lem_416 aux_sym_6035).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v aux_sym_6589 h_step_36671 => aux_sym_6589 (Finset.mem_union_left _ h_step_36671)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v aux_sym_6589 e aux_sym_7719
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v aux_sym_6589)) (aux_le_lem_4310 v aux_sym_7719))
  have h_step_32574 : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v aux_sym_6589
    rw [hξ, map_div₀, h_step_29792 v aux_sym_6589, div_one]
  have h_step_51857 : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v aux_sym_6589
    rw [h_step_26295, map_div₀, h_step_29792 v aux_sym_6589, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have h_step_13447 := le_of_exp_finset_lem_4 h_step_12211 h_step_28908 T m m r hm0 hm0 hr0
    (fun v aux_sym_6589 h => by
      rw [h_step_32574 v aux_sym_6589] at h ⊢
      exact exp_le_of_finset_lem_3 hp₁ (hST v aux_sym_6589) h)
    (fun v aux_sym_6589 h => by
      rw [h_step_32574 v aux_sym_6589] at h
      exact absurd (hsub v aux_sym_6589 e₁ he₁) (not_le.mpr h))
    (fun v aux_sym_6589 h => by
      rw [h_step_51857 v aux_sym_6589] at h ⊢
      exact exp_le_of_finset_lem_3 hp₂ (hST v aux_sym_6589) h)
  have h_step_34282 := aux_sym_6339 ξ
  have h_step_49696 := aux_sym_6339 e₁
  have h_step_41129 := aux_sym_6339 e₂
  have h_step_42514 := le_of_finset_lem_129 S
  have h_step_17229 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux_sym_2961 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have aux_sym_1236 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have h_step_34992 : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left h_step_34282 (by norm_num) aux_sym_1236
  have h_step_49460 : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using log_le_lem_657 ξ 1
  have h_step_22382 : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) aux_sym_1236
  have h_step_44936 : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := log_le_lem_657 e₂ e₁
  have h_step_24761 : aux_decl_841 T ≤ aux_decl_841 S + 2 * ht δ :=
    le_trans (le_of_finset_lem_10 _ _) (by linarith [aux_sym_8866 δ])
  have habc := hA F hd ξ h_step_12211 h_step_28908
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [h_step_44047]
    linarith [aux_le_lem_992 e₁ (ξ * δ), aux_sym_8418 ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_step_4046 := abs_nonneg A
  nlinarith [mul_nonneg h_step_4046 h_step_49696, mul_nonneg h_step_4046 h_step_41129, mul_nonneg h_step_4046 h_step_42514,
    mul_nonneg h_step_4046 hD]

end AuxNs3019
