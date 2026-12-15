module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement UniqueFactorizationMonoid

private lemma card_nat_deg_le_of_irred_lem (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have mvpoly_poly_tot_deg_le_lem_206 : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero mvpoly_poly_tot_deg_le_lem_206]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma nat_deg_le_lem_216 (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := card_nat_deg_le_of_irred_lem (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma abelian_heights_mem_of_irred_lem {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, h_eq_hyp_7968⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm h_eq_hyp_7968]
  exact Multiset.mem_toFinset.mpr hq

private lemma abelian_heights_le_lem_870 {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith


private lemma log_height_finrank_le_of_abs_lem_2 (hR : IsCoeffNatDegAbsNeZeroPred4) (K : Type) [Field K] [NumberField K]
    (m : ℤ) (Y : ℝ) (hY : 2 ≤ Y) (hm : |(m : ℝ)| ≤ 2 * Y) :
    ht (m : K) ≤ (linearRecurrenceDef_232 1 2 : ℝ) * log Y := by
  refine hR 1 2 K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m) (natDegree_X_sub_C m).le
    (fun i => ?_) (by simp)
  have h_mem_hyp_2592 : 2 * Y ≤ Y ^ 2 := by nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans h_mem_hyp_2592
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    nlinarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma FinrankStruct98 (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self


private lemma sum_le_lem_1156 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) (Y : ℝ)
    (hY : (sumDef_258 C r a J : ℝ) ≤ Y) :
    2 ≤ Y ∧
      3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) + 1 ≤ log Y ∧
      (J : ℝ) < Y ^ (1 / ((a : ℝ) + 1) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 + 2 * J * J + ∑ s ∈ range (r + 1), linearRecurrenceDef_46 C s J :=
    ⟨_, rfl⟩
  have hT : (sumDef_258 C r a J : ℝ) = (3 : ℝ) ^ N + ((J : ℝ) + 1) ^ (2 * (a + 1)) := by
    rw [hN, sumDef_258]; push_cast; ring
  rw [hT] at hY
  have h_step_hyp_5782 : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
  have h_ideal_le_hyp_14 : 0 ≤ ((J : ℝ) + 1) ^ (2 * (a + 1)) := by positivity
  have h_step_hyp_39882 : (3 : ℝ) ^ N ≤ Y := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h_lt_hyp_2004 : 0 < Y := by linarith
    rw [Real.le_log_iff_exp_le  h_lt_hyp_2004]
    have hy : 3 * log 2 + J *   log (2 * J) + ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) + 1 ≤
        (N : ℝ) := by
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h_eq_hyp_502 : (J : ℝ) * log (2 * J) ≤ 2 * J * J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · simp [h]
        · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast h
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * J)
          nlinarith
      rw [hN]; push_cast; linarith
    calc exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) + 1)
        ≤ exp N := exp_le_exp.mpr hy
      _ = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ N := pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) N
      _ ≤ Y := h_step_hyp_39882
  · have hJY : ((J : ℝ) + 1) ^ (2 * (a + 1)) ≤ Y := by
      have : (0 : ℝ) ≤ 3 ^ N := by positivity
      linarith
    have h1 : (((J : ℝ) + 1) ^ (2 * (a + 1))) ^ (1 / ((a : ℝ) + 1) / 2) ≤
        Y ^ (1 / ((a : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (by positivity) hJY (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have he : ((2 * (a + 1) : ℕ) : ℝ) * (1 / ((a : ℝ) + 1) / 2) = 1 := by
      push_cast; field_simp
    rw [he, Real.rpow_one] at h1
    linarith

theorem abelian_heights_eq_lem_402 : IsArtinGaloisEqPred310 := by
  intro C h_step_hyp_32552 h_eq_hyp_5778 h_step_hyp_47110 hRoot h_step_hyp_53560 r A a J Y hY f u v D m core_arithmetic_eq_zero_lem_46 hfr h_step_hyp_40776 h_step_hyp_22856 hm zmodDef_48
  obtain ⟨h_mem_hyp_2592, hL, hPJ⟩ := sum_le_lem_1156 C r a J Y hY
  obtain ⟨η, h_step_hyp_62146⟩ : ∃ η : ℝ, η = 1 / ((a : ℝ) + 1) := ⟨_, rfl⟩
  rw [← h_step_hyp_62146] at hPJ ⊢
  have hη : 0 < η := by rw [h_step_hyp_62146]; positivity
  obtain ⟨c, h_step_hyp_53444⟩ : ∃ c : ℝ, c = linearRecurrenceDef_232 r A := ⟨_, rfl⟩
  obtain ⟨c₁, h_step_hyp_52120⟩ : ∃ c : ℝ, c = linearRecurrenceDef_232 1 2 := ⟨_, rfl⟩
  obtain ⟨c', h_step_hyp_8686⟩ : ∃ c : ℝ, c = linearRecurrenceDef_152 r A := ⟨_, rfl⟩
  have hc := hRoot r A
  have hc₁ := log_height_finrank_le_of_abs_lem_2 hRoot
  have hc' := h_step_hyp_53560 r A
  rw [← h_step_hyp_53444] at hc
  rw [← h_step_hyp_52120] at hc₁
  rw [← h_step_hyp_8686] at hc'
  have hc0 : 0 ≤ c := by rw [h_step_hyp_53444]; positivity
  have h_ne_zero_hyp_634 : 0 ≤ c₁ := by rw [h_step_hyp_52120]; positivity
  have h_poly_hyp_90 : 0 ≤ c' := by rw [h_step_hyp_8686]; positivity
  obtain ⟨j₁, h_step_hyp_11528⟩ : ∃ j : ℕ, j = 2 * r * (a + 1) *
      (3 * (linearRecurrenceDef_232 r A + linearRecurrenceDef_232 1 2) + linearRecurrenceDef_152 r A + 1) := ⟨_, rfl⟩
  have h_step_hyp_41356 : linearRecurrenceDef_208 r A a = r * j₁ := by rw [h_step_hyp_11528]; rfl
  have hj : (r : ℝ) * (3 * (c + c₁) + c' + 1) ≤ j₁ * (η / 2) := by
    apply le_of_eq
    rw [h_step_hyp_11528, h_step_hyp_62146, h_step_hyp_53444, h_step_hyp_52120, h_step_hyp_8686]
    push_cast
    field_simp
  rw [h_step_hyp_41356]
  suffices key : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ range J ∧ ∃ p : ℕ, p.Prime ∧ Y ^ (η / 2) < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ))) → #S ≤ r * j₁ by
    have aux : ∀ S : Finset ℤ, (∀ i ∈ S, (∃ n < J, (n : ℤ) = i) ∧ ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)) →
        #S ≤ r * j₁ := by
      intro S hS
      classical
      have hinj : Set.InjOn Int.toNat S := by
        intro a ha b hb hab
        obtain ⟨⟨k, -, rfl⟩, -⟩ := hS a ha
        obtain ⟨⟨l, -, rfl⟩, -⟩ := hS b hb
        simp only [Int.toNat_natCast] at hab
        rw [hab]
      rw [← card_image_of_injOn hinj]
      apply key
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      obtain ⟨⟨k, hk, rfl⟩, hq⟩ := hS i hi
      simp only [Int.toNat_natCast]
      exact ⟨mem_range.mpr hk, hq⟩
    exact aux _ (fun i hi => by
      simp only [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      exact ⟨by simpa using h1, h2⟩)
  intro S hS
  by_contra! hlt
  have h_lt_hyp_2004 : 0 < Y := by linarith
  have h_le_hyp_4022 : 0 < log Y := log_pos (by linarith)
  have h_log_le_hyp_12 : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow h_lt_hyp_2004 _
  have h_step_hyp_23872 : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr core_arithmetic_eq_zero_lem_46
  have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (nat_deg_le_lem_216 _ h_step_hyp_23872).trans IsPolyCoeffNatDegLePred6
  have h_step_hyp_49644 : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨h_step_hyp_1844, p, hp, hpP, h_nat_deg_hyp, hp2⟩ := hS i hi
    have matrix_linear_eq_lem_8968 : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_nat_deg_hyp (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, h_step_hyp_46626⟩ :=
      h_eq_hyp_5778 f (m + i) p hp matrix_linear_eq_lem_8968 hp1 (zmodDef_48 i (mem_range.mp h_step_hyp_1844))
    exact ⟨g, abelian_heights_mem_of_irred_lem h_step_hyp_23872 hgm hgi hgd, p, hp, hpP, h_nat_deg_hyp, hp2, hgm,
      hgi, hgd, h_step_hyp_46626⟩
  choose! convexMeasureDef_320 h_le_hyp_13138 h_prod_mem_hyp_4 using h_step_hyp_49644
  obtain ⟨g, I, hIS, h_integrable_hyp_158, h_exists_hyp_126⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, convexMeasureDef_320 i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h_le_hyp_13138
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h_exists_hyp_126)
  obtain ⟨-, -, -, -, -, -, h_step_hyp_112, h_step_hyp_1928, -⟩ := h_prod_mem_hyp_4 i₀ (hIS hi₀)
  rw [h_integrable_hyp_158 i₀ hi₀] at h_step_hyp_112 h_step_hyp_1928
  obtain ⟨K, _, _, α, h_step_hyp_8126, htop⟩ := FinrankStruct98 g h_step_hyp_112
  have h_eq_hyp_4122 : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := h_step_hyp_1928
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, h_step_hyp_8126, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α h_step_hyp_8126) h_step_hyp_112.ne_zero).trans
      ((natDegree_le_of_dvd h_step_hyp_1928 h_step_hyp_23872).trans IsPolyCoeffNatDegLePred6)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply zmodDef_48 i hi
    have h_step_hyp_14612 : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := h_eq_hyp_4122
    rw [h_step_hyp_14612, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ K).injective_int (h0.trans (map_zero _).symm)
  have h_eq_hyp_8394 : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧
        w.valuation K (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, h_nat_deg_hyp, hp2, -, -, -, hw⟩ := h_prod_mem_hyp_4 i (hIS hi)
    rw [h_integrable_hyp_158 i hi] at hw
    obtain ⟨w, h_eq_hyp_6708, hwv⟩ := hw K α h_step_hyp_8126
    refine ⟨p, w, hp, hpP.le, h_eq_hyp_6708, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact h_step_hyp_32552 K α f u v D (m + i) p hp h_eq_hyp_4122 h_step_hyp_22856 h_nat_deg_hyp hp2 w h_eq_hyp_6708 hwv
  have h_step_hyp_20806 := h_step_hyp_47110 (finrank ℚ K) J K rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi h_eq_hyp_8394
  have h_eq_hyp_4642 := hc K α f Y h_mem_hyp_2592 core_arithmetic_eq_zero_lem_46 hfr h_step_hyp_40776 h_eq_hyp_4122
  have h_step_hyp_17804 := hc₁ K m Y h_mem_hyp_2592 hm
  have hdisc := hc' K α f Y h_mem_hyp_2592 core_arithmetic_eq_zero_lem_46 hfr h_step_hyp_40776 h_eq_hyp_4122 htop
  have h_step_hyp_10380 := abelian_heights_le_lem_870 α (m : K)
  have hCs : (linearRecurrenceDef_46 C (finrank ℚ K) J : ℝ) ≤
      ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) :=
    single_le_sum (f := fun s => (linearRecurrenceDef_46 C s J : ℝ)) (fun s _ => Nat.cast_nonneg _)
      (mem_range.mpr (by omega))
  rw [h_log_le_hyp_12] at h_step_hyp_20806
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have h_eq_hyp_3440 : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast h_exists_hyp_126
  set s : ℝ := ((finrank ℚ K : ℕ) : ℝ) with h_step_hyp_2560
  have hs0 : 1 ≤ s := by rw [h_step_hyp_2560]; exact_mod_cast hs1
  have h_lt_hyp_96 : s ≤ r := by rw [h_step_hyp_2560]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans h_lt_hyp_96
  set L := log Y with h_log_abs_hyp_20
  have h_le_hyp_2704 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have prop_fld_2190 : 0 ≤ ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) :=
    sum_nonneg (fun s _ => Nat.cast_nonneg _)
  have h_log_eq_hyp_6 : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr K : ℝ)|
  set CK : ℝ := (linearRecurrenceDef_46 C (finrank ℚ K) J : ℝ) with hCK
  set M : ℝ := 3 * log 2 + 3 * (c + c₁) * L + J * log (2 * J) +
    ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + CK) + D' := by
    have h := h_step_hyp_20806
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + CK) * s =
        s * (3 * ht' + J * log (2 * J) + CK) + D' := by
      field_simp
      ring
    linarith
  have h2 : 3 * ht' + J * log (2 * J) + CK ≤ M := by
    rw [hM]; nlinarith
  have prop_fld_1538 : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (c + c₁)) h_le_hyp_4022.le
    linarith
  have h3 : s * (3 * ht' + J * log (2 * J) + CK) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right h_lt_hyp_96 prop_fld_1538)
  have h4 : D' ≤ r * (c' * L) := by
    have : c' * L ≤ r * (c' * L) :=
      le_mul_of_one_le_left (mul_nonneg h_poly_hyp_90 h_le_hyp_4022.le) hR1
    linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right h_eq_hyp_3440 (by positivity)
  have core_arithmetic_eq_lem_23628 : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj h_le_hyp_4022.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ) + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have h_step_hyp_50598 : 0 ≤ η / 2 * L := by positivity
  have hrM : (r : ℝ) * M = r * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (linearRecurrenceDef_46 C s J : ℝ)) + r * (3 * (c + c₁)) * L := by
    rw [hM]; ring
  have h_dvd_hyp_98 : N * (η / 2 * L) ≤ r * (3 * (c + c₁) + c' + 1) * L - r := by
    have h_eq_hyp_32 : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L =
        r * (3 * (c + c₁)) * L + r * (c' * L) + r * L := by ring
    linarith
  have h_step_hyp_48100 : (j₁ + 1) * (η / 2 * L) = j₁ * (η / 2) * L + η / 2 * L := by ring
  linarith

end Corollaries.ArtinGaloisNs2296
