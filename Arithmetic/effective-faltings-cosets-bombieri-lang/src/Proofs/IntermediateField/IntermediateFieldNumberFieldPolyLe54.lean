module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real NumberField IsDedekindDomain Module aux_sym_4157 UniqueFactorizationMonoid

private lemma poly_card_le_lem (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have aux_sym_8200 : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero aux_sym_8200]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma poly_le_lem_140 (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := poly_card_le_lem (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma mem_of_poly_lem_22 {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, h_step_45794⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm h_step_45794]
  exact Multiset.mem_toFinset.mpr hq

private lemma log_le_lem_657 {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith


private lemma aux_le_lem_4174 (hR : numberFieldPolyLogDef_8) (K : Type) [Field K] [NumberField K]
    (m : ℤ) (Y : ℝ) (hY : 2 ≤ Y) (hm : |(m : ℝ)| ≤ 2 * Y) :
    ht (m : K) ≤ (auxDef_13550 1 2 : ℝ) * log Y := by
  refine hR 1 2 K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m) (natDegree_X_sub_C m).le
    (fun i => ?_) (by simp)
  have h_step_33477 : 2 * Y ≤ Y ^ 2 := by nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans h_step_33477
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    nlinarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma number_field_lem_4 (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self


private lemma log_sum_le_lem_51 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) (Y : ℝ)
    (hY : (aux_sym_4215 C r a J : ℝ) ≤ Y) :
    2 ≤ Y ∧
      3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) + 1 ≤ log Y ∧
      (J : ℝ) < Y ^ (1 / ((a : ℝ) + 1) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 + 2 * J * J + ∑ s ∈ range (r + 1), auxDef_3205 C s J :=
    ⟨_, rfl⟩
  have hT : (aux_sym_4215 C r a J : ℝ) = (3 : ℝ) ^ N + ((J : ℝ) + 1) ^ (2 * (a + 1)) := by
    rw [hN, aux_sym_4215]; push_cast; ring
  rw [hT] at hY
  have h_step_5069 : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
  have h_step_41093 : 0 ≤ ((J : ℝ) + 1) ^ (2 * (a + 1)) := by positivity
  have h_step_35208 : (3 : ℝ) ^ N ≤ Y := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h_step_48149 : 0 < Y := by linarith
    rw [Real.le_log_iff_exp_le  h_step_48149]
    have hy : 3 * log 2 + J *   log (2 * J) + ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) + 1 ≤
        (N : ℝ) := by
      have aux_sym_7560 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h_step_3082 : (J : ℝ) * log (2 * J) ≤ 2 * J * J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · simp [h]
        · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast h
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * J)
          nlinarith
      rw [hN]; push_cast; linarith
    calc exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) + 1)
        ≤ exp N := exp_le_exp.mpr hy
      _ = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ N := pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) N
      _ ≤ Y := h_step_35208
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

theorem aux_lem_4407 : auxDef_2132 := by
  intro C h_step_28682 h_step_33213 h_step_41639 hRoot h_step_47409 r A a J Y hY f u v D m aux_sym_706 hfr h_step_36023 h_step_20222 hm aux_sym_1515
  obtain ⟨h_step_33477, hL, hPJ⟩ := log_sum_le_lem_51 C r a J Y hY
  obtain ⟨η, h_step_55017⟩ : ∃ η : ℝ, η = 1 / ((a : ℝ) + 1) := ⟨_, rfl⟩
  rw [← h_step_55017] at hPJ ⊢
  have hη : 0 < η := by rw [h_step_55017]; positivity
  obtain ⟨c, h_step_47321⟩ : ∃ c : ℝ, c = auxDef_13550 r A := ⟨_, rfl⟩
  obtain ⟨c₁, h_step_46147⟩ : ∃ c : ℝ, c = auxDef_13550 1 2 := ⟨_, rfl⟩
  obtain ⟨c', h_step_7631⟩ : ∃ c : ℝ, c = auxDef_9011 r A := ⟨_, rfl⟩
  have hc := hRoot r A
  have hc₁ := aux_le_lem_4174 hRoot
  have hc' := h_step_47409 r A
  rw [← h_step_47321] at hc
  rw [← h_step_46147] at hc₁
  rw [← h_step_7631] at hc'
  have hc0 : 0 ≤ c := by rw [h_step_47321]; positivity
  have h_step_18112 : 0 ≤ c₁ := by rw [h_step_46147]; positivity
  have h_step_51377 : 0 ≤ c' := by rw [h_step_7631]; positivity
  obtain ⟨j₁, h_step_10131⟩ : ∃ j : ℕ, j = 2 * r * (a + 1) *
      (3 * (auxDef_13550 r A + auxDef_13550 1 2) + auxDef_9011 r A + 1) := ⟨_, rfl⟩
  have h_step_36500 : auxDef_12113 r A a = r * j₁ := by rw [h_step_10131]; rfl
  have hj : (r : ℝ) * (3 * (c + c₁) + c' + 1) ≤ j₁ * (η / 2) := by
    apply le_of_eq
    rw [h_step_10131, h_step_55017, h_step_47321, h_step_46147, h_step_7631]
    push_cast
    field_simp
  rw [h_step_36500]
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
  have h_step_48149 : 0 < Y := by linarith
  have h_step_14704 : 0 < log Y := log_pos (by linarith)
  have h_step_660 : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow h_step_48149 _
  have h_step_21156 : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr aux_sym_706
  have aux_sym_8921 : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (poly_le_lem_140 _ h_step_21156).trans aux_sym_8921
  have h_step_43947 : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨h_step_1603, p, hp, hpP, h_step_5827, hp2⟩ := hS i hi
    have aux_sym_7039 : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_step_5827 (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, h_step_41195⟩ :=
      h_step_33213 f (m + i) p hp aux_sym_7039 hp1 (aux_sym_1515 i (mem_range.mp h_step_1603))
    exact ⟨g, mem_of_poly_lem_22 h_step_21156 hgm hgi hgd, p, hp, hpP, h_step_5827, hp2, hgm,
      hgi, hgd, h_step_41195⟩
  choose! aux_sym_4045 h_step_47354 h_step_12352 using h_step_43947
  obtain ⟨g, I, hIS, h_step_48458, h_step_13974⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, aux_sym_4045 i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h_step_47354
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h_step_13974)
  obtain ⟨-, -, -, -, -, -, h_step_86, h_step_1674, -⟩ := h_step_12352 i₀ (hIS hi₀)
  rw [h_step_48458 i₀ hi₀] at h_step_86 h_step_1674
  obtain ⟨K, _, _, α, h_step_7144, htop⟩ := number_field_lem_4 g h_step_86
  have h_step_23326 : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := h_step_1674
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, h_step_7144, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α h_step_7144) h_step_86.ne_zero).trans
      ((natDegree_le_of_dvd h_step_1674 h_step_21156).trans aux_sym_8921)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply aux_sym_1515 i hi
    have h_step_12877 : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := h_step_23326
    rw [h_step_12877, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ K).injective_int (h0.trans (map_zero _).symm)
  have h_step_48086 : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧
        w.valuation K (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, h_step_5827, hp2, -, -, -, hw⟩ := h_step_12352 i (hIS hi)
    rw [h_step_48458 i hi] at hw
    obtain ⟨w, h_step_38512, hwv⟩ := hw K α h_step_7144
    refine ⟨p, w, hp, hpP.le, h_step_38512, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact h_step_28682 K α f u v D (m + i) p hp h_step_23326 h_step_20222 h_step_5827 hp2 w h_step_38512 hwv
  have h_step_18408 := h_step_41639 (finrank ℚ K) J K rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi h_step_48086
  have h_step_26911 := hc K α f Y h_step_33477 aux_sym_706 hfr h_step_36023 h_step_23326
  have h_step_15711 := hc₁ K m Y h_step_33477 hm
  have hdisc := hc' K α f Y h_step_33477 aux_sym_706 hfr h_step_36023 h_step_23326 htop
  have h_step_9130 := log_le_lem_657 α (m : K)
  have hCs : (auxDef_3205 C (finrank ℚ K) J : ℝ) ≤
      ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) :=
    single_le_sum (f := fun s => (auxDef_3205 C s J : ℝ)) (fun s _ => Nat.cast_nonneg _)
      (mem_range.mpr (by omega))
  rw [h_step_660] at h_step_18408
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have h_step_19525 : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast h_step_13974
  set s : ℝ := ((finrank ℚ K : ℕ) : ℝ) with h_step_2211
  have hs0 : 1 ≤ s := by rw [h_step_2211]; exact_mod_cast hs1
  have h_step_2664 : s ≤ r := by rw [h_step_2211]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans h_step_2664
  set L := log Y with h_step_47527
  have h_step_9983 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have aux_sym_10051 : 0 ≤ ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) :=
    sum_nonneg (fun s _ => Nat.cast_nonneg _)
  have h_step_11388 : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr K : ℝ)|
  set CK : ℝ := (auxDef_3205 C (finrank ℚ K) J : ℝ) with hCK
  set M : ℝ := 3 * log 2 + 3 * (c + c₁) * L + J * log (2 * J) +
    ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + CK) + D' := by
    have h := h_step_18408
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + CK) * s =
        s * (3 * ht' + J * log (2 * J) + CK) + D' := by
      field_simp
      ring
    linarith
  have h2 : 3 * ht' + J * log (2 * J) + CK ≤ M := by
    rw [hM]; nlinarith
  have aux_sym_7333 : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (c + c₁)) h_step_14704.le
    linarith
  have h3 : s * (3 * ht' + J * log (2 * J) + CK) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right h_step_2664 aux_sym_7333)
  have h4 : D' ≤ r * (c' * L) := by
    have : c' * L ≤ r * (c' * L) :=
      le_mul_of_one_le_left (mul_nonneg h_step_51377 h_step_14704.le) hR1
    linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right h_step_19525 (by positivity)
  have aux_sym_10106 : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj h_step_14704.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ) + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have h_step_44797 : 0 ≤ η / 2 * L := by positivity
  have hrM : (r : ℝ) * M = r * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (auxDef_3205 C s J : ℝ)) + r * (3 * (c + c₁)) * L := by
    rw [hM]; ring
  have h_step_21241 : N * (η / 2 * L) ≤ r * (3 * (c + c₁) + c' + 1) * L - r := by
    have h_step_256 : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L =
        r * (3 * (c + c₁)) * L + r * (c' * L) + r * L := by ring
    linarith
  have h_step_42554 : (j₁ + 1) * (η / 2 * L) = j₁ * (η / 2) * L + η / 2 * L := by ring
  linarith

end AuxNs3019.AuxNs5030
