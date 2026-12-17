module

public import Proofs.Measure.MeasureNumberFieldComplexLt
public import Proofs.Measure.MeasureNumberFieldIdealLt
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq26
public import Proofs.Measure.MeasureGaloisNumberField34
public import Proofs.Calculus.PrimeComplexDeriv2
public import Proofs.Calculus.ComplexDerivNhdsLt4
public import Proofs.NumberField.NumberFieldComplexDeriv

@[expose] public section

namespace aux_sym_9833

open Complex LSeries NumberField

open scoped Classical in
theorem of_galois_intermediate_field_lem (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → AuxNs2067 (idealAlgHomPrimeDef L) (primeDef_167 L) δ) :
    numberFieldComplexDerivDef_6 K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set aux_sym_9083 : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have h_step_15771 : aux_sym_9083.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [aux_sym_9083])
  have hm0 : 0 < m := Nat.card_pos
  have aux_sym_1930 : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨h_step_31340, h_step_24277, -⟩ := aux_lem_678 L
  have h_step_28567 : ∀ p, ∑ c ∈ aux_sym_9083, idealAlgHomPrimeDef L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ aux_sym_9083)
      fun c _ _ => h_step_31340 c p).trans (h_step_24277 p)
  have h_step_46845 : ∀ c p, idealAlgHomPrimeDef L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => h_step_31340 c p) (Finset.mem_univ c)).trans (h_step_24277 p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (numberFieldIdealCardDef K p : ℝ) with hr
  have h_step_40890 : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ aux_sym_9083, idealAlgHomPrimeDef L c p := by
    intro p hp h_step_5827
    exact galois_finrank_eq_of_intermediate_field_lem L K hp (fun hd => h_step_5827 (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ aux_sym_9083, idealAlgHomPrimeDef L c p = 0 := by
    intro p hpS hp
    have h_step_5827 : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [h_step_40890 p hp h_step_5827, sub_self]
  set aux_sym_4889 : ℕ → ℂ := primeComplexDef_8 fun p => (numberFieldIdealCardDef K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => primeComplexDef_8 fun p => (idealAlgHomPrimeDef L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ aux_sym_9083, idealAlgHomPrimeDef L c p : ℝ) : ℂ) with hg
  have h_step_2469 : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have aux_sym_9763 : ∀ p, p.Prime → ‖(numberFieldIdealCardDef K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases h_step_5827 : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) h_step_5827))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [h_step_40890 p hp h_step_5827]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (h_step_28567 p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(idealAlgHomPrimeDef L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (h_step_31340 c p)]
    exact h_step_46845 c p
  have hsplit : logMul aux_sym_4889 = (n / m : ℂ) • (∑ c ∈ aux_sym_9083, logMul (a c)) + logMul (primeComplexDef_8 g) := by
    funext k
    simp only [logMul, hfK, ha, hg, primeComplexDef_8, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have h_step_28347 : logMul (primeComplexDef_8 g) = primeComplexDef_8 fun p => log p * g p := by
    funext k
    simp only [logMul, primeComplexDef_8]
    split_ifs <;> simp
  have h_step_37247 : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [h_step_2469 p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (primeComplexDef_8 g))) := by
    rw [h_step_28347]
    exact complex_deriv_of_prime_lem_2 h_step_37247
  have hQ := aux_lem_30964 L
  have h_step_29948 := aux_lem_678 L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul aux_sym_4889) w - 1 / (w - 1) := by
    intro δ hδ aux_sym_5513
    choose u hud hu using fun c =>
      complex_deriv_lt_lem_8 h_step_29948 hQ hδ aux_sym_5513.le (h δ hδ aux_sym_5513) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ aux_sym_9083, u c w + LSeries (logMul (primeComplexDef_8 g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        of_prime_complex_lem_2 (hab c) hw
      have hsg : LSeriesSummable (logMul (primeComplexDef_8 g)) w :=
        of_prime_complex_lem_2 (prime_norm_le_of_complex_lem h_step_2469) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := complex_sum_eq_lem_3 (fun k => (idealAlgHomPrimeDef L c k * Real.log k : ℂ)) w
        have e2 := complex_log_eq_lem_5 (idealAlgHomPrimeDef L c)
        rw [hu c w hw, hcard, e1, show a c = primeComplexDef_8 fun k => (idealAlgHomPrimeDef L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, h_step_15771, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast aux_sym_1930.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, h_step_43943, h_step_52251⟩ := complex_deriv_lt_lem hcont
  obtain ⟨aux_sym_8602, h_step_3438, hζ⟩ := complex_deriv_lt_of_number_field_lem K
  have habs : abscissaOfAbsConv aux_sym_4889 ≤ 1 := le_of_prime_complex_lem aux_sym_9763
  refine of_number_field_complex_lem K (P := LSeries aux_sym_4889) (h := aux_sym_8602) (G := G) h_step_3438 h_step_43943
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := aux_sym_4889) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [h_step_52251 w hw]
    ring
  · have aux_sym_7858 := complex_sum_eq_lem_3 (fun k => (numberFieldIdealCardDef K k : ℂ)) w
    rw [hζ w hw, aux_sym_7858]

end aux_sym_9833
