module
public import Proofs.MatrixLinear.MatrixLinearNs846LinIndepEq
public import Proofs.PolynomialRings.MatrixLinearNs846PolynomialRingsEq
public import Proofs.CoreArithmetic.MatrixLinearNs846CoreArithmeticNe
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
open NumberField IsDedekindDomain Module Polynomial
open scoped Nat


theorem artin_galois_prop_lem_142 (hI : IsLogPrimeEqZeroPred2) (h_mem_hyp_686 : MvpolyPolyPrimeSpectrumStruct) (hU : ArtinGaloisNs1518) :
    IsPrimeSpectrumIdealFinrankLePred := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ g δ l w w' u π t O hl h_log_height_eq_hyp_10 h_step_hyp_62400 hfin IsPolyCoeffNatDegLePred6 hcomp h_step_hyp_28640 nat_deg_lt_fld_2 h_step_hyp_15080 h_step_hyp_25280
    ht hgen h_step_hyp_13586 hres hrank
  classical
  have hsq : ∀ c : L, algebraMap K K' (algebraMap L K c) = algebraMap L' K' (algebraMap L L' c) :=
    fun c => by simpa using RingHom.congr_fun hcomp.1 c
  have hpos : ∀ x : K', x ≠ 0 → 0 < O.valuation x := fun x hx => (Valuation.pos_iff _).2 hx
  have hunit : ∀ c : L', w'.valuation L' c = 1 → O.valuation (algebraMap L' K' c) = 1 := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : algebraMap L' K' c ∈ O := (hres c).2 hc.le
    have h2 : (algebraMap L' K' c)⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hres _).2 (by rw [map_inv₀, hc, inv_one])
    have h3 := (O.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at h3
    exact le_antisymm ((O.valuation_le_one_iff _).2 h1)
      ((inv_le_one₀ (hpos _ ((_root_.map_ne_zero _).2 hc0))).1 h3)
  have hw1 : ∀ z : L, w.valuation L z = 1 → w'.valuation L' (algebraMap L L' z) = 1 := by
    intro z hz
    have hlt : ¬ w'.valuation L' (algebraMap L L' z) < 1 := fun h => by
      have := (h_step_hyp_28640 z).1 h
      rw [hz] at this
      exact lt_irrefl _ this
    have hlt' : ¬ w'.valuation L' (algebraMap L L' z⁻¹) < 1 := fun h => by
      have := (h_step_hyp_28640 z⁻¹).1 h
      rw [map_inv₀, hz, inv_one] at this
      exact lt_irrefl _ this
    rw [map_inv₀, map_inv₀] at hlt'
    push_neg at hlt hlt'
    have hp : 0 < w'.valuation L' (algebraMap L L' z) := lt_of_lt_of_le zero_lt_one hlt
    exact le_antisymm ((one_le_inv₀ hp).1 hlt') hlt
  set P := algebraMap K K' (algebraMap L K π) with hP
  have hL : ∀ c : L, c ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' (algebraMap L K c)) = O.valuation P ^ m := by
    intro c hc
    obtain ⟨h_step_hyp_17952, h_ne_zero_hyp_1776⟩ := w.valuation_exists_uniformizer L
    have matrix_linear_le_lem_662 : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    have h_val_hyp_198 : w.valuation L π = WithZero.exp (-1 : ℤ) := by
      have hle : WithZero.exp (-1 : ℤ) ≤ w.valuation L π := h_ne_zero_hyp_1776 ▸ h_step_hyp_25280 h_step_hyp_17952 (h_ne_zero_hyp_1776 ▸ matrix_linear_le_lem_662)
      have coeff_ne_zero_of_val_lem : w.valuation L π ≠ 0 := (Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2
      have hlt := h_step_hyp_15080
      rw [← WithZero.exp_log coeff_ne_zero_of_val_lem] at hle hlt ⊢
      rw [← WithZero.exp_zero] at hlt
      have h1 := WithZero.exp_le_exp.1 hle
      have h2 := WithZero.exp_lt_exp.1 hlt
      congr 1
      omega
    have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    set m := WithZero.log (w.valuation L c) with hm
    have hz : w.valuation L (c * π ^ m) = 1 := by
      rw [map_mul, map_zpow₀, h_val_hyp_198, ← WithZero.exp_log hc0, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← hm]
      simp
    have h1 := hunit _ (hw1 _ hz)
    rw [← hsq, map_mul, map_zpow₀, map_mul, map_zpow₀, map_mul, map_zpow₀] at h1
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1⟩
  set T := algebraMap L' K' t with hT
  set τ := O.valuation T with hτ
  have h_le_hyp_10528 : T ^ δ ! = P := by rw [hT, ← map_pow, ht, hP, hsq]
  have h_le_hyp_11726 : τ ^ δ ! = O.valuation P := by rw [hτ, ← map_pow, h_le_hyp_10528]
  have hP0 : P ≠ 0 := by simpa [hP] using nat_deg_lt_fld_2
  have h_lt_hyp_516 : ∀ c : L', w'.valuation L' c < 1 → O.valuation (algebraMap L' K' c) < 1 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hres c).2 hc.le)) fun h1 => ?_
    have h2 : algebraMap L' K' c⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (hres _).1 h2
    rw [map_inv₀] at h3
    exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc0, hc⟩))
  have hP1 : O.valuation P < 1 := by
    rw [hP, hsq]
    exact h_lt_hyp_516 _ ((h_step_hyp_28640 π).2 h_step_hyp_15080)
  have hN : 0 < δ ! := Nat.factorial_pos δ
  have h_le_hyp_8702 : 0 < τ := by
    refine hpos _ fun h => hP0 ?_
    rw [← h_le_hyp_10528, h, zero_pow hN.ne']
  have hτ1 : τ < 1 := by
    by_contra h
    push_neg at h
    exact absurd (h_le_hyp_11726 ▸ one_le_pow₀ h) (not_le.2 hP1)
  have hinj : Function.Injective (τ ^ · : ℤ → O.ValueGroup) := (zpow_right_strictAnti₀ h_le_hyp_8702 hτ1).injective
  have hK : ∀ y : K, y ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ m : ℤ,
      O.valuation (algebraMap K K' y) ^ k = τ ^ ((δ ! : ℤ) * m) := by
    intro y hy
    obtain ⟨k, core_arithmetic_exists_lem_758, h_le_hyp_6022, c, hc0, h_eq_hyp_9468⟩ := hI _ K K' (algebraMap K K') O δ hfin IsPolyCoeffNatDegLePred6 y hy
    have zmodDef_48 : ∀ r ∈ Algebra.adjoin L (Set.range u), r ≠ 0 →
        ∃ m : ℤ, O.valuation (algebraMap K K' r) = O.valuation P ^ m := by
      intro r hr hr0
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨Q, rfl⟩ := hr
      have h_ne_zero_hyp_604 : Q ≠ 0 := by
        rintro rfl
        simp at hr0
      have mvpoly_poly_coeff_eq_lem_106 : algebraMap K K' (MvPolynomial.aeval u Q) =
          MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.map (algebraMap L L') Q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
        exact congrArg (fun f => MvPolynomial.eval₂ f (algebraMap K K' ∘ u) Q) hcomp.1
      have h_eq_hyp_802 : MvPolynomial.map (algebraMap L L') Q ≠ 0 := by
        simpa using (MvPolynomial.map_injective _ (algebraMap L L').injective).ne h_ne_zero_hyp_604
      obtain ⟨d, core_arithmetic_exists_lem_828, h_step_hyp_42908⟩ := h_mem_hyp_686 L' K' g (algebraMap K K' ∘ u) w' O h_step_hyp_13586
        (fun q polynomial_rings_eq_lem_1442 hq => (hrank q polynomial_rings_eq_lem_1442 hq).2) _ h_eq_hyp_802
      rw [MvPolynomial.coeff_map] at core_arithmetic_exists_lem_828 h_step_hyp_42908
      rw [← hsq] at h_step_hyp_42908
      have h_le_hyp_5720 : Q.coeff d ≠ 0 := fun h => core_arithmetic_exists_lem_828 (by rw [h, map_zero])
      obtain ⟨m, hm⟩ := hL _ h_le_hyp_5720
      refine ⟨m, ?_⟩
      change O.valuation (algebraMap K K' (MvPolynomial.aeval u Q)) = _
      rw [mvpoly_poly_coeff_eq_lem_106, h_step_hyp_42908, hm]
    have h_mem_hyp_1790 := c.2
    rw [IntermediateField.mem_adjoin_iff_div] at h_mem_hyp_1790
    obtain ⟨r, hr, s, hs, hrs⟩ := h_mem_hyp_1790
    have h_le_hyp_10988 : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_div] at hrs
      exact h_le_hyp_10988 hrs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [div_zero] at hrs
      exact h_le_hyp_10988 hrs
    obtain ⟨m₁, hm₁⟩ := zmodDef_48 r hr hr0
    obtain ⟨m₂, hm₂⟩ := zmodDef_48 s hs hs0
    refine ⟨k, core_arithmetic_exists_lem_758, h_le_hyp_6022, m₁ - m₂, ?_⟩
    rw [h_eq_hyp_9468, IntermediateField.algebraMap_apply, hrs, map_div₀, map_div₀, hm₁, hm₂, ← zpow_sub₀
      (ne_of_gt (hpos _ hP0)), ← h_le_hyp_11726, ← zpow_natCast, ← zpow_mul]
  have hK' : ∀ y : K, y ≠ 0 → ∃ n : ℤ, O.valuation (algebraMap K K' y) = τ ^ n := by
    intro y hy
    obtain ⟨k, core_arithmetic_exists_lem_758, h_le_hyp_6022, m, hm⟩ := hK y hy
    obtain ⟨j, hj⟩ := Nat.dvd_factorial core_arithmetic_exists_lem_758 h_le_hyp_6022
    refine ⟨j * m, (pow_left_inj₀ zero_le' zero_le' core_arithmetic_exists_lem_758.ne').1 ?_⟩
    rw [hm, ← zpow_natCast, ← zpow_mul, hj]
    congr 1
    push_cast
    ring
  have h_step_hyp_42562 : ∀ a b : ℤ, τ ^ a ≤ τ ^ b ↔ b ≤ a := fun a b => (zpow_right_strictAnti₀ h_le_hyp_8702 hτ1).le_iff_ge
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ y : K, y ≠ 0 ∧ O.valuation (algebraMap K K' y) = τ ^ (d : ℤ) :=
    ⟨δ !, hN, algebraMap L K π, (_root_.map_ne_zero _).2 nat_deg_lt_fld_2, by rw [zpow_natCast, h_le_hyp_11726]⟩
  set d := Nat.find hex with hd
  obtain ⟨core_arithmetic_exists_lem_828, ϖ, h_ne_zero_hyp_1776, hϖ⟩ := Nat.find_spec hex
  have log_height_le_lem_26 : ∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' y) = τ ^ ((d : ℤ) * m) := by
    intro y hy
    obtain ⟨n, hn⟩ := hK' y hy
    have h_le_hyp_5720 : (d : ℤ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828.ne'
    have hr : 0 ≤ n % d := Int.emod_nonneg _ h_le_hyp_5720
    have hr' : n % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast core_arithmetic_exists_lem_828)
    have hnd : (d : ℤ) * (n / d) + n % d = n := by
      exact Int.mul_ediv_add_emod n d
    by_cases h0 : n % d = 0
    · refine ⟨n / d, ?_⟩
      rw [hn]
      congr 1
      linarith
    · exfalso
      have hz : O.valuation (algebraMap K K' (y / ϖ ^ (n / d))) = τ ^ (((n % d).toNat : ℕ) : ℤ) := by
        rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, hϖ, ← zpow_mul, ← zpow_sub₀ h_le_hyp_8702.ne',
          Int.toNat_of_nonneg hr]
        congr 1
        linarith
      exact Nat.find_min hex (show (n % d).toNat < d by omega)
        ⟨by omega, _, div_ne_zero hy (zpow_ne_zero _ h_ne_zero_hyp_1776), hz⟩
  obtain ⟨e, hde⟩ : d ∣ δ ! := by
    obtain ⟨m, hm⟩ := log_height_le_lem_26 _ ((_root_.map_ne_zero (algebraMap L K)).2 nat_deg_lt_fld_2)
    rw [← h_le_hyp_11726, ← zpow_natCast] at hm
    have h1 := hinj hm
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (d : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      have : (0 : ℤ) < δ ! := by exact_mod_cast hN
      omega
    exact ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h1⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at hde; exact absurd hde hN.ne'
    · exact h
  have h_le_hyp_8584 : e ≤ δ := by
    obtain ⟨k, core_arithmetic_exists_lem_758, h_le_hyp_6022, m, hm⟩ := hK ϖ h_ne_zero_hyp_1776
    rw [hϖ, ← zpow_natCast, ← zpow_mul] at hm
    have h1 := hinj hm
    rw [hde] at h1
    push_cast at h1
    have h2 : (k : ℤ) = e * m := by
      have h_le_hyp_5720 : (d : ℤ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828.ne'
      apply mul_left_cancel₀ h_le_hyp_5720
      linarith
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (e : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      omega
    have h3 : e ∣ k := ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h2⟩
    exact (Nat.le_of_dvd core_arithmetic_exists_lem_758 h3).trans h_le_hyp_6022
  have h_ne_zero_hyp_1802 : algebraMap K K' ϖ ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_hyp_1776
  set s := T ^ d / algebraMap K K' ϖ with hs
  have artin_galois_eq_lem_3870 : algebraMap K K' ϖ * s = T ^ d := by
    rw [hs]
    field_simp
  set ε := algebraMap L K π / ϖ ^ e with hε
  have artin_galois_eq_lem_7136 : s ^ e = algebraMap K K' ε := by
    rw [hs, div_pow, ← pow_mul, ← hde, h_le_hyp_10528, hε, map_div₀, map_pow]
  have prop_fld_734 : O.valuation (algebraMap K K' ε) = 1 := by
    rw [hε, map_div₀, map_pow, map_div₀, map_pow, hϖ, zpow_natCast, ← pow_mul, ← hde, h_le_hyp_11726]
    exact div_self (ne_of_gt (hpos _ hP0))
  have h_val_hyp_92 : (l : 𝓞 L') ∈ w'.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_eq_hyp_10
    have h2 : w'.valuation L' (l : L') < 1 := by simpa using (h_step_hyp_28640 (l : L)).2 h1
    simpa using (w'.valuation_lt_one_iff_mem (K := L') (l : 𝓞 L')).1 (by simpa using h2)
  have he1 : O.valuation (e : K') = 1 := by
    have hnot : (e : 𝓞 L') ∉ w'.asIdeal := by
      intro hmem
      have hcop : IsCoprime (e : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => absurd (Nat.le_of_dvd he0 h) (by omega)))
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 L') * e + b * l) ∈ w'.asIdeal :=
        w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left _ hmem) (w'.asIdeal.mul_mem_left _ h_val_hyp_92)
      have h2 : ((a : 𝓞 L') * e + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L') hab
      rw [h2] at h1
      exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hw : w'.valuation L' (e : L') = 1 := by
      refine le_antisymm (by simpa using w'.valuation_le_one (K := L') (e : 𝓞 L')) ?_
      by_contra hlt
      push_neg at hlt
      exact hnot ((w'.valuation_lt_one_iff_mem (K := L') _).1 (by simpa using hlt))
    simpa using hunit _ hw
  have h_step_hyp_49914 : O.valuation (algebraMap K K' ϖ) < 1 := by
    rw [hϖ, zpow_natCast]
    exact pow_lt_one₀ zero_le' hτ1 core_arithmetic_exists_lem_828.ne'
  have h_step_hyp_1116 : ∀ c : K, O.valuation (algebraMap K K' c) < 1 →
      O.valuation (algebraMap K K' c) ≤ O.valuation (algebraMap K K' ϖ) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨m, hm⟩ := log_height_le_lem_26 c hc0
    rw [hm, hϖ, h_step_hyp_42562]
    rw [hm, ← zpow_zero τ, ← not_le, h_step_hyp_42562, not_le] at hc
    have core_arithmetic_eq_lem_3242 : (0 : ℤ) < d := by exact_mod_cast core_arithmetic_exists_lem_828
    have hm1 : 1 ≤ m := by
      have := pos_of_mul_pos_right hc core_arithmetic_eq_lem_3242.le
      omega
    nlinarith
  have h_mem_hyp_368 : ∀ y : K', y ≠ 0 → ∃ n : ℕ, O.valuation (algebraMap K K' ϖ) ^ n < O.valuation y := by
    intro y hy
    have polynomial_rings_eq_lem_1442 : algebraMap L L' π ≠ 0 := (_root_.map_ne_zero _).2 nat_deg_lt_fld_2
    obtain ⟨k, hk⟩ := (hrank _ polynomial_rings_eq_lem_1442 ((h_step_hyp_28640 π).2 h_step_hyp_15080)).1 y⁻¹
    have h1 := (O.valuation_le_one_iff _).2 hk
    rw [map_mul, map_inv₀, map_pow, ← hsq, mul_inv_le_iff₀ (hpos _ hy), one_mul, map_pow] at h1
    have h2 : O.valuation (algebraMap K K' ϖ) ^ e = O.valuation P := by
      rw [hϖ, zpow_natCast, ← pow_mul, ← hde, h_le_hyp_11726]
    refine ⟨e * k + 1, ?_⟩
    rw [pow_succ, pow_mul, h2]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (hpos _ hP0) _) h_step_hyp_49914) h1
  have hUs := hU K K' O s ε ϖ e artin_galois_eq_lem_7136 prop_fld_734 he1 h_step_hyp_49914 h_step_hyp_1116 h_mem_hyp_368
  have hxQ : ∀ x : K', ∃ Q : K[X], aeval T Q = x := by
    intro x
    have hint : IsIntegral K T := ⟨X ^ (δ !) - C (algebraMap L K π), monic_X_pow_sub_C _ hN.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, h_le_hyp_10528]
      exact sub_self _⟩
    have hx : x ∈ IntermediateField.adjoin K {T} := hgen ▸ IntermediateField.mem_top
    have hx' : x ∈ (IntermediateField.adjoin K {T}).toSubalgebra := hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨Q, hQ⟩ := hx'
    exact ⟨Q, hQ⟩
  let H : K[X] → ℕ → K[X] := fun Q r =>
    ∑ j ∈ Q.support with j % d = r, C (Q.coeff j * ϖ ^ (j / d)) * X ^ (j / d)
  have h_exists_hyp_268 : ∀ Q : K[X], aeval T Q = ∑ r ∈ Finset.range d, T ^ r * aeval s (H Q r) := by
    intro Q
    have h_abs_hyp_36 : ∀ j, algebraMap K K' (Q.coeff j) * T ^ j =
        T ^ (j % d) * (algebraMap K K' (Q.coeff j * ϖ ^ (j / d)) * s ^ (j / d)) := by
      intro j
      have hj : T ^ j = T ^ (j % d) * (T ^ d) ^ (j / d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hj, ← artin_galois_eq_lem_3870, map_mul, map_pow, mul_pow]
      ring
    calc aeval T Q = ∑ j ∈ Q.support, algebraMap K K' (Q.coeff j) * T ^ j := by
          rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      _ = ∑ r ∈ Finset.range d, ∑ j ∈ Q.support with j % d = r, algebraMap K K' (Q.coeff j) * T ^ j :=
          (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (Nat.mod_lt j core_arithmetic_exists_lem_828)) _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [H, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [h_abs_hyp_36 j, (Finset.mem_filter.1 hj).2]
          simp only [map_mul, aeval_C, map_pow, aeval_X]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := hxQ x
  rw [h_exists_hyp_268 Q] at hx0 ⊢
  have hz : ∀ r, T ^ r * aeval s (H Q r) ≠ 0 →
      ∃ m : ℤ, O.valuation (T ^ r * aeval s (H Q r)) = τ ^ ((r : ℤ) + d * m) := by
    intro r hr
    have hr' : aeval s (H Q r) ≠ 0 := fun h => hr (by rw [h, mul_zero])
    obtain ⟨c, hc⟩ := hUs _ hr'
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact hr' hc
    obtain ⟨m, hm⟩ := log_height_le_lem_26 c hc0
    exact ⟨m, by rw [map_mul, map_pow, hc, hm, ← zpow_natCast, ← zpow_add₀ h_le_hyp_8702.ne']⟩
  obtain ⟨abelianHeightsDef_526, hr0, hmax⟩ := Finset.exists_max_image (Finset.range d)
    (fun r => O.valuation (T ^ r * aeval s (H Q r))) ⟨0, Finset.mem_range.2 core_arithmetic_exists_lem_828⟩
  have h_step_hyp_21172 : T ^ abelianHeightsDef_526 * aeval s (H Q abelianHeightsDef_526) ≠ 0 := by
    intro h
    apply hx0
    refine Finset.sum_eq_zero fun r hr => ?_
    have := hmax r hr
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact this
  obtain ⟨m0, hm0⟩ := hz abelianHeightsDef_526 h_step_hyp_21172
  refine ⟨t ^ ((abelianHeightsDef_526 : ℤ) + d * m0), ?_⟩
  rw [Valuation.map_sum_eq_of_lt _ hr0, hm0, map_zpow₀, map_zpow₀]
  intro r hr
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
  rcases eq_or_ne (T ^ r * aeval s (H Q r)) 0 with h | h
  · rw [h, map_zero]
    exact hpos _ h_step_hyp_21172
  refine lt_of_le_of_ne (hmax r hr.1) fun heq => hr.2 ?_
  obtain ⟨m, hm⟩ := hz r h
  rw [hm, hm0] at heq
  have h1 := congrArg (· % (d : ℤ)) (hinj heq)
  simp only [Int.add_mul_emod_self_left] at h1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr.1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr0)] at h1
  exact_mod_cast h1

public theorem artin_galois_eq_lem_9102 : IsPrimeSpectrumIdealFinrankLePred :=
  artin_galois_prop_lem_142 lin_indep_eq_lem_20 polynomial_rings_eq_lem_3382 core_arithmetic_ne_zero_lem_522

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
