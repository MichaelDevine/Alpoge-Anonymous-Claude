module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart15
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart28
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart3
import Proofs.AbelianHeights.CorollariesFinPlaceIdealPart2

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def coreArithmeticDef_444 (e H : ℕ) : ℕ := IsAbelianHeightsLePred68 e (IsCoreArithmeticLePred226 e H + 1) * (e + 2) + 1

theorem abelian_heights_le_lem_484 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    coreArithmeticDef_444 e H ≤ coreArithmeticDef_444 e' H' := by
  unfold coreArithmeticDef_444
  gcongr
  exact abelian_heights_le_lem_650 he (Nat.add_le_add_right (core_arithmetic_le_lem_1602 he hH) 1)

theorem abelian_heights_eq_lem_1144 : Primrec₂ coreArithmeticDef_444 := by
  have hq : Primrec fun p : ℕ × ℕ => IsCoreArithmeticLePred226 p.1 p.2 := core_arithmetic_eq_lem_15684
  have hr : Primrec fun p : ℕ × ℕ => IsAbelianHeightsLePred68 p.1 (IsCoreArithmeticLePred226 p.1 p.2 + 1) :=
    abelian_heights_eq_lem_2348.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma abelian_heights_le_lem_450 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ IsPrimeSpectrumIdealNormIdealLtPred4 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma abelian_heights_le_lem_206 {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (h_ideal_hyp_46 : aeval x q ≠ 0) :
    IsPrimeSpectrumIdealNormIdealLtPred4 (g * q) x ≤ IsPrimeSpectrumIdealNormIdealLtPred4 g x + abelianHeightsDef_184 (aeval x q) := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred4 abelianHeightsDef_184
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine prime_spectrum_ideal_norm_le_of_abs_lem
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((prime_spectrum_val_abs_lt_lem_2 x).union (prime_spectrum_val_abs_lt_lem_4 hgx)).subset fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176)
    (prime_spectrum_val_abs_lt_lem_4 h_ideal_hyp_46) ?_
  rintro v (core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176)
  · exact Or.inl (Or.inl core_arithmetic_eq_lem_15176)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at core_arithmetic_eq_lem_15176
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) core_arithmetic_eq_lem_15176

private lemma nat_deg_le_lem_84 {P : ℚ[X]} {e H : ℕ} (h : AbelianHeightsNs242 P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma poly_coeff_eq_zero_lem_12 {e K : ℕ} (hK : 1 ≤ K) : AbelianHeightsNs242 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem abelian_heights_prop_lem_204 {f g : ℚ[X]} {e H : ℕ} (core_arithmetic_eq_zero_lem_46 : f ≠ 0) (hgf : g ∣ f) (hf : AbelianHeightsNs242 f e H)
    (hg : AbelianHeightsNs242 g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : IsNatDegNeZeroPred4 F f ε B) : IsNatDegNeZeroPred4 F g ε (B + coreArithmeticDef_444 e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul core_arithmetic_eq_zero_lem_46
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := right_ne_zero_of_mul core_arithmetic_eq_zero_lem_46
  have hq : AbelianHeightsNs242 q e (IsCoreArithmeticLePred226 e H + 1) :=
    (core_arithmetic_prop_lem_2240 core_arithmetic_eq_zero_lem_46 hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := IsAbelianHeightsLePred68 e (IsCoreArithmeticLePred226 e H + 1) with hR
  have hC : (coreArithmeticDef_444 e H : ℝ) = R * (e + 2) + 1 := by
    simp [coreArithmeticDef_444, hR]
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have IsPolyCoeffNatDegLePred6 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast nat_deg_le_lem_84 hg
  have diff_on_diff_exists_lem_8 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := abelian_heights_le_lem_450 g x
  have h0 := log_height_le_lem_50 x
  rw [hC]
  by_cases h_ideal_hyp_46 : aeval x q = 0
  · have hx : ht x ≤ R := abelian_heights_le_lem_374 polynomial_rings_eq_lem_1442 hq F x h_ideal_hyp_46
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx h_ideal_hyp_46
    have h1 := h x hfx
    have h2 := abelian_heights_le_lem_206 g q x hgx          h_ideal_hyp_46
    have h3 := finrank_lt_lem_50 F (aeval           x q) h_ideal_hyp_46
    have h4 := nat_deg_abs_le_of_coprime_lem_2 (isCoprime_one_right (x := q)) hq (poly_coeff_eq_zero_lem_12 (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 polynomial_rings_eq_lem_1442, Nat.cast_add] at h1
    nlinarith

end Corollaries
