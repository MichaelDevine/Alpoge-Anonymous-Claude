import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs4397

lemma aux_le_lem_6229 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma eq_of_number_field_place_lem_13 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := aux_le_lem_6229 w m
  have hn := aux_le_lem_6229 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma aux_eq_lem_3452 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (aux_sym_104 t).map f = aux_sym_104 (f t) := by
  simp [aux_sym_104, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma aux_eq_lem_176 (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma aux_sym_7982 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (aux_sym_6589 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have aux_sym_8012 : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have h_step_5277 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_step_37723 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra aux_sym_8036
  have h_step_40283 : O.valuation (t : L) < 1 := lt_of_le_of_ne h_step_37723 aux_sym_8036
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h_step_40283
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) aux_sym_6589
  rw [h_step_5277, h2] at h3
  exact lt_irrefl _ h3

lemma log_le_lem_32 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma aux_lem_358 {a ap K C0 B L aux_sym_6886 : ℝ} (hap : ap = max a 0) (h_step_30267 : 0 ≤ aux_sym_6886)
    (hps : aux_sym_6886 ≤ K + 3 * L) (h_step_34892 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (aux_sym_8976 : 3 * L - C0 ≤ a * aux_sym_6886 + B) : False := by
  have h_step_10395 : 0 ≤ ap := hap ▸ le_max_right _ _
  have aux_sym_7858 : a * aux_sym_6886 ≤ ap * (K + 3 * L) :=
    calc a * aux_sym_6886 ≤ ap * aux_sym_6886 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_step_30267
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_step_10395
  nlinarith

end AuxNs4397

theorem aux_lem_13699 : auxDef_10584 := by
  intro h_step_50477 h_step_14151 h_step_41516 aux_sym_2575 h_step_35481 h_step_10666 a ha b B hF
  obtain ⟨R, h_step_12408, h_step_40940⟩ := aux_sym_2575
  obtain ⟨c, t₀, hc0, h_step_42243⟩ := h_step_35481
  set ap := max a 0 with hap
  have h_step_44055 : ap < 1 := max_lt ha one_pos
  have h_step_10395 : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with aux_sym_9176
  have h_step_39353 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have h_step_15035 : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_step_5425 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have aux_sym_9449 : t₀ ≤ t := by omega
  have h_step_15171 : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_step_34892 : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [h_step_15171]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have aux_sym_3024 : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', h_step_49532, hb'⟩, habs, h_step_3460, h_step_13691⟩ := h_step_10666 t a' h_step_5425 rfl
  have h_step_44910 : (13 : ℤ) ≤ t := by exact_mod_cast h_step_5425
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have aux_sym_7333 : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have aux_sym_6804 : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) aux_sym_7333.ne')
  have aux_sym_1930 : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') aux_sym_7333.ne'
  have h_step_25714 : aux_decl_507 (1 + 1) (aux_sym_104 (t : ℤ)) N := by
    intro κ _ h_step_20780
    rw [AuxNs4397.aux_eq_lem_3452]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at h_step_20780
    obtain ⟨aux_sym_10106, hp⟩ := mul_ne_zero_iff.1 h_step_20780
    simp only [eq_intCast, Int.cast_natCast]
    exact (h_step_41516 κ (t : κ) aux_sym_10106).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
      (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, h_step_49971⟩ := h_step_50477 ℚ n aux_sym_1930
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * aux_sym_127 ((C ((t : ℚ) / c) * (X - 1)).map σ) ((aux_sym_104 (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at h_step_3460
      norm_num at h_step_3460
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, AuxNs4397.aux_eq_lem_3452]
      simp only [map_div₀, map_natCast]
      exact h_step_42243 t aux_sym_9449
  have aux_sym_5417 : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (aux_sym_104 (t : ℤ)) →
        AuxNs4408 O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → AuxNs4408 O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := h_step_40940 (t : ℤ) L D O x y aux_sym_3024 hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun aux_sym_6589 => h.2 (AuxNs4397.aux_sym_7982 O t h_step_5425 a' rfl aux_sym_6589)⟩
  obtain ⟨A, hA, h_step_52168, aux_sym_8976⟩ := h_step_14151 ℚ 1 R (aux_sym_104 (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) aux_sym_6804 h_step_12408 h_step_25714 h_step_49532 hb' hp aux_sym_5417
  have hS' : ∀ w ∉ S, AuxNs919 2 A w.1 := by
    intro w hw
    obtain ⟨aux_sym_4595, h_step_43837⟩ := AuxNs4397.eq_of_number_field_place_lem_13 w (small 2) M (hS w hw)
    have h_step_27032 := aux_sym_4595
    have aux_sym_2075 : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast aux_sym_2075
    rw [hq] at aux_sym_4595
    have h_step_45376 := (AuxNs4397.eq_of_number_field_place_lem_13 w 78 q aux_sym_4595).1
    have h_step_40197 := AuxNs4397.eq_of_number_field_place_lem_13 w 6 13 (by norm_num at h_step_45376 ⊢; exact h_step_45376)
    have aux_sym_799 : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_step_40197.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, h_step_40197.1, aux_sym_799, h_step_43837]; norm_num
    rw [Int.cast_natCast] at h_step_27032
    exact h_step_52168 w hN1 h_step_27032
  have h_step_5138 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := aux_sym_8976 _ h_step_5138
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, AuxNs4397.aux_eq_lem_176,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_step_41314 : (13 : ℝ) ≤ t := by exact_mod_cast h_step_5425
  have h_step_26088 : (0 : ℝ) < t := by linarith only [h_step_41314]
  have aux_sym_7039 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have h_step_21241 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 h_step_3460
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at h_step_21241 ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_step_26088.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have h_step_2664 : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨h_step_29550, h_step_29288⟩ := AuxNs4397.log_le_lem_32 h_step_41314
  have hps : primeSum_2 (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := h_step_49971
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos h_step_2664 h_step_29550),
      Real.log_mul h_step_2664.ne' h_step_29550.ne'] at h
    rw [hK]; linarith only [h, h_step_29288]
  rw [aux_sym_7039, sub_zero] at hb
  exact AuxNs4397.aux_lem_358 hap hS0 hps h_step_34892
    (by linarith only [hb, h_step_13691, hlg, aux_sym_9176])

end aux_sym_5167.aux_sym_7962.AuxNs1254
