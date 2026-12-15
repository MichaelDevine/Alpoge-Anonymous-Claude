module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEqPart2

@[expose] public section

namespace CoreArithmeticNs242

open NumberField IsDedekindDomain Module AbcStatement Corollaries Polynomial

def IsAbelianHeightsLePred114 (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem abelian_heights_le_lem_108 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    IsAbelianHeightsLePred114 c d ≤ IsAbelianHeightsLePred114 c' d := by
  unfold IsAbelianHeightsLePred114
  have := h d
  omega

theorem computable_prop_lem_26 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (IsAbelianHeightsLePred114 c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem core_arithmetic_eq_lem_17072 {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem val_eq_of_prime_spectrum_lem_6 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (core_arithmetic_eq_lem_15176 : v ∉ primeSpectrumFinPlaceValDef x) : v.valuation F x = 1 := by
  by_contra h
  exact core_arithmetic_eq_lem_15176 ((val_iff_of_prime_spectrum_lem_14 hx).mpr h)

theorem abelian_heights_prop_lem_700 {c : ℕ → ℕ} (hc : IsCoreArithmeticEqPred2990 c) :
    IsCoreArithmeticEqPred1566 (IsAbelianHeightsLePred114 c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [IsAbelianHeightsLePred114, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with h_step_hyp_44500
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have coeff_ne_zero_of_val_lem : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have polynomial_rings_eq_lem_5398 : α₁ - α₂ ≠ 0 := coeff_ne_zero_of_val_lem hx₁ hx₂ h12
  have h_step_hyp_6212 : α₁ - α₃ ≠ 0 := coeff_ne_zero_of_val_lem hx₁ hx₃ h13
  have h_step_hyp_27486 : α₂ - α₃ ≠ 0 := coeff_ne_zero_of_val_lem hx₂ hx₃ h23
  have h_step_hyp_24906 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have h_eq_hyp_7880 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have h_step_hyp_47954 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ primeSpectrumFinPlaceValDef (e₁ - e₂) ∪ primeSpectrumFinPlaceValDef (e₁ - e₃) ∪ primeSpectrumFinPlaceValDef (e₂ - e₃) with h_step_hyp_60652
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v core_arithmetic_eq_lem_15176
    simp only [h_step_hyp_60652, Finset.mem_union, not_or] at core_arithmetic_eq_lem_15176
    obtain ⟨⟨⟨h_mem_hyp_2832, h_val_hyp_180⟩, h_step_hyp_52818⟩, h_step_hyp_23998⟩ := core_arithmetic_eq_lem_15176
    refine ⟨?_, ?_, ?_⟩
    · refine core_arithmetic_eq_lem_17072 (hα₁ v h_mem_hyp_2832) (hα₂ v h_mem_hyp_2832)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, val_eq_of_prime_spectrum_lem_6 h_step_hyp_24906 h_val_hyp_180]
    · refine core_arithmetic_eq_lem_17072 (hα₁ v h_mem_hyp_2832) (hα₃ v h_mem_hyp_2832)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, val_eq_of_prime_spectrum_lem_6 h_eq_hyp_7880 h_step_hyp_52818]
    · refine core_arithmetic_eq_lem_17072 (hα₂ v h_mem_hyp_2832) (hα₃ v h_mem_hyp_2832)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, val_eq_of_prime_spectrum_lem_6 h_step_hyp_47954 h_step_hyp_23998]
  have IsCoreArithmeticLePred400 : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have coreArithmeticDef_2008 : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with h_step_hyp_27284
  set w := (α₂ - α₃) / (α₁ - α₃) with h_step_hyp_2108
  have hu : AbelianHeightsNs324 T u := by
    refine ⟨div_ne_zero polynomial_rings_eq_lem_5398 h_step_hyp_6212, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_27284, map_div₀, h1, h2, div_one]
  have hw : AbelianHeightsNs324 T w := by
    refine ⟨div_ne_zero h_step_hyp_27486 h_step_hyp_6212, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_2108, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [h_step_hyp_27284, h_step_hyp_2108, one_mul, one_mul, ← add_div, div_eq_one_iff_eq h_step_hyp_6212]; ring
  have h_eq_hyp_2500 := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [log_height_log_eq_zero_lem_2, add_zero] at h_eq_hyp_2500
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have polynomial_rings_eq_lem_774 : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← IsCoreArithmeticLePred400, h_step_hyp_27284]; field_simp
  have h_step_hyp_57022 : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [h_step_hyp_2108]; field_simp
  have h_eq_hyp_6290 : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, h_step_hyp_57022, polynomial_rings_eq_lem_774, ← coreArithmeticDef_2008]; ring
  have h_step_hyp_17168 : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← coreArithmeticDef_2008]; field_simp; ring
  have h_analytic_hyp : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with h_step_hyp_29808
  have L2 : ht (2 : F) = Real.log 2 := by
    have := log_abs_le_lem_132 (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have h_le_hyp_4022 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have val_fld_5668 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := abelian_heights_le_lem_870 e₂ e₁
  have h31 := abelian_heights_le_lem_870 e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (abelian_heights_le_lem_870 _ _).trans (by linarith [log_height_le_lem_150 (e₂ - e₁) u])
  have h_witt_eq_hyp_10 : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := abelian_heights_le_lem_870 (1 : F) u; rw [log_height_log_eq_zero_lem_2] at this; linarith
  have primeSpectrumIdealPrimeDef : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := finrank_ne_zero_lem_20 t 2
    rw [h_eq_hyp_6290] at h
    have := log_height_le_lem_150 ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [h_step_hyp_17168]
    have a1 := log_height_le_lem_150 (t + (e₃ - e₁) / t) 2
    have a2 := log_le_lem_156 t ((e₃ - e₁) / t)
    have a3 := log_height_le_lem_150 (e₃ - e₁) t
    linarith
  have h_le_hyp_15230 : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [h_analytic_hyp]
    have mvpoly_poly_eq_lem_1986 := log_le_lem_156 (α₁ ^ 2) e₁
    have polynomial_rings_eq_lem_4406 := finrank_ne_zero_lem_20 α₁ 2
    push_cast at polynomial_rings_eq_lem_4406
    linarith
  have hT : primeSpectrumIdealNormIdealDef_10 T ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have linear_recurrence_eq_lem_486 := witt_subspace_le_of_prime_spectrum_lem (S ∪ primeSpectrumFinPlaceValDef (e₁ - e₂) ∪ primeSpectrumFinPlaceValDef (e₁ - e₃))
      (primeSpectrumFinPlaceValDef (e₂ - e₃))
    have linear_recurrence_eq_lem_500 := witt_subspace_le_of_prime_spectrum_lem (S ∪ primeSpectrumFinPlaceValDef (e₁ - e₂)) (primeSpectrumFinPlaceValDef (e₁ - e₃))
    have linear_recurrence_eq_lem_320 := witt_subspace_le_of_prime_spectrum_lem S (primeSpectrumFinPlaceValDef (e₁ - e₂))
    have p1 := abs_le_lem_1994 (e₁ - e₂)
    have p2 := abs_le_lem_1994 (e₁ - e₃)
    have core_arithmetic_ne_zero_lem_70 := abs_le_lem_1994 (e₂ - e₃)
    rw [h_step_hyp_60652]
    linarith
  have h_eq_hyp_6714 := abelian_heights_le_lem_870 e₁ e₂
  have h_eq_hyp_2564 := abelian_heights_le_lem_870 e₁ e₃
  have h_eq_hyp_7186 := abelian_heights_le_lem_870 e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := log_height_le_lem_88 e₁
  have polynomial_rings_not_lem_24 := log_height_le_lem_88 e₂
  have convexMeasureDef_106 := log_height_le_lem_88 e₃
  have convexMeasureDef_254 := prime_spectrum_log_le_lem_4 S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S with hX
  have val_fld_2864 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 T :=
    by linarith [prime_spectrum_log_le_lem_4 T]
  have h_le_hyp_286 : 1 + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := h_eq_hyp_2500.trans (mul_le_mul_of_nonneg_left h_le_hyp_286 hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end CoreArithmeticNs242
