import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace CoreArithmeticNs2570

lemma core_arithmetic_le_lem_4066 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma witt_subspace_eq_of_fin_place_lem_76 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := core_arithmetic_le_lem_4066 w m
  have hn := core_arithmetic_le_lem_4066 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma artin_galois_eq_lem_2092 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (mvpolyPolyAbsDef t).map f = mvpolyPolyAbsDef (f t) := by
  simp [mvpolyPolyAbsDef, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma val_le_of_inf_place_lem (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma card_eq_of_zmod_lem_24 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (core_arithmetic_eq_lem_15176 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have polynomial_rings_le_lem_1402 : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have h_step_hyp_6042 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_norm_le_hyp_118 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra coeff_ne_zero_of_val_lem
  have h_lt_hyp_1672 : O.valuation (t : L) < 1 := lt_of_le_of_ne h_norm_le_hyp_118 coeff_ne_zero_of_val_lem
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h_lt_hyp_1672
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) core_arithmetic_eq_lem_15176
  rw [h_step_hyp_6042, h2] at h3
  exact lt_irrefl _ h3

lemma log_le_lem_82 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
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

lemma abelian_heights_le_of_abs_lem {a ap K C0 B L mvpolyPolyIdealDef_138 : ℝ} (hap : ap = max a 0) (h_le_hyp_8444 : 0 ≤ mvpolyPolyIdealDef_138)
    (hps : mvpolyPolyIdealDef_138 ≤ K + 3 * L) (h_eq_hyp_6070 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : 3 * L - C0 ≤ a * mvpolyPolyIdealDef_138 + B) : False := by
  have h_le_hyp_2822 : 0 ≤ ap := hap ▸ le_max_right _ _
  have matrix_linear_eq_lem_9940 : a * mvpolyPolyIdealDef_138 ≤ ap * (K + 3 * L) :=
    calc a * mvpolyPolyIdealDef_138 ≤ ap * mvpolyPolyIdealDef_138 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_le_hyp_8444
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_le_hyp_2822
  nlinarith

end CoreArithmeticNs2570

theorem discr_exists_lem_4 : IsWittSubspaceEqPred1204 := by
  intro h_prod_le_hyp_18 h_le_hyp_3870 h_step_hyp_46990 prop_fld_480 h_le_hyp_9956 h_step_hyp_12104 a ha b B hF
  obtain ⟨R, h_step_hyp_14068, h_step_hyp_46352⟩ := prop_fld_480
  obtain ⟨c, t₀, hc0, h_sum_hyp_258⟩ := h_le_hyp_9956
  set ap := max a 0 with hap
  have h_lt_hyp_1824 : ap < 1 := max_lt ha one_pos
  have h_le_hyp_2822 : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with val_fld_5594
  have h_log_lt_hyp_46 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have h_step_hyp_17044 : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_le_hyp_1462 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have matrix_linear_exists_lem_1318 : t₀ ≤ t := by omega
  have h_log_hyp_156 : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_eq_hyp_6070 : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [h_log_hyp_156]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have absDef_164 : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', h_ne_zero_hyp_1856, hb'⟩, habs, h_step_hyp_3934, h_le_hyp_3772⟩ := h_step_hyp_12104 t a' h_le_hyp_1462 rfl
  have h_le_hyp_12508 : (13 : ℤ) ≤ t := by exact_mod_cast h_le_hyp_1462
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have prop_fld_1538 : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have val_fld_4070 : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) prop_fld_1538.ne')
  have core_arithmetic_le_lem_1142 : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') prop_fld_1538.ne'
  have h_step_hyp_29096 : AbsStruct18 (1 + 1) (mvpolyPolyAbsDef (t : ℤ)) N := by
    intro κ _ h_ne_zero_hyp_710
    rw [CoreArithmeticNs2570.artin_galois_eq_lem_2092]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at h_ne_zero_hyp_710
    obtain ⟨core_arithmetic_eq_lem_23628, hp⟩ := mul_ne_zero_iff.1 h_ne_zero_hyp_710
    simp only [eq_intCast, Int.cast_natCast]
    exact (h_step_hyp_46990 κ (t : κ) core_arithmetic_eq_lem_23628).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
                                                                  (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, h_le_hyp_13786⟩ := h_prod_le_hyp_18 ℚ n core_arithmetic_le_lem_1142
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * mass_2 ((C ((t : ℚ) / c) * (X - 1)).map σ) ((mvpolyPolyAbsDef (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at h_step_hyp_3934
      norm_num at h_step_hyp_3934
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, CoreArithmeticNs2570.artin_galois_eq_lem_2092]
      simp only [map_div₀, map_natCast]
      exact h_sum_hyp_258 t matrix_linear_exists_lem_1318
  have diff_on_diff_exists_lem_8 : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (mvpolyPolyAbsDef (t : ℤ)) →
        CoreArithmeticNs2582 O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → CoreArithmeticNs2582 O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := h_step_hyp_46352 (t : ℤ) L D O x y absDef_164 hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun core_arithmetic_eq_lem_15176 => h.2 (CoreArithmeticNs2570.card_eq_of_zmod_lem_24 O t h_le_hyp_1462 a' rfl core_arithmetic_eq_lem_15176)⟩
  obtain ⟨A, hA, h_step_hyp_58940, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := h_le_hyp_3870 ℚ 1 R (mvpolyPolyAbsDef (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) val_fld_4070 h_step_hyp_14068 h_step_hyp_29096 h_ne_zero_hyp_1856 hb' hp diff_on_diff_exists_lem_8
  have hS' : ∀ w ∉ S, GoodReduction 2 A w.1 := by
    intro w hw
    obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, h_mem_hyp_3364⟩ := CoreArithmeticNs2570.witt_subspace_eq_of_fin_place_lem_76 w (small 2) M (hS w hw)
    have h_step_hyp_30618 := polynomial_rings_eq_of_mvpoly_poly_lem_560
    have log_height_le_lem_26 : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast log_height_le_lem_26
    rw [hq] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_eq_hyp_7878 := (CoreArithmeticNs2570.witt_subspace_eq_of_fin_place_lem_76 w 78 q polynomial_rings_eq_of_mvpoly_poly_lem_560).1
    have h_eq_hyp_7014 := CoreArithmeticNs2570.witt_subspace_eq_of_fin_place_lem_76 w 6 13 (by norm_num at h_eq_hyp_7878 ⊢; exact h_eq_hyp_7878)
    have core_arithmetic_eq_lem_1284 : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_eq_hyp_7014.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, h_eq_hyp_7014.1, core_arithmetic_eq_lem_1284, h_mem_hyp_3364]; norm_num
    rw [Int.cast_natCast] at h_step_hyp_30618
    exact h_step_hyp_58940 w hN1 h_step_hyp_30618
  have h_eq_hyp_862 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := polynomial_rings_le_of_mvpoly_poly_lem_152 _ h_eq_hyp_862
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, CoreArithmeticNs2570.val_le_of_inf_place_lem,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_norm_le_hyp_128 : (13 : ℝ) ≤ t := by exact_mod_cast h_le_hyp_1462
  have h_le_hyp_7280 : (0 : ℝ) < t := by linarith only [h_norm_le_hyp_128]
  have matrix_linear_eq_lem_8968 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have h_dvd_hyp_98 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 h_step_hyp_3934
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at h_dvd_hyp_98 ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_le_hyp_7280.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have h_lt_hyp_96 : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨h_step_hyp_33564, h_le_hyp_8162⟩ := CoreArithmeticNs2570.log_le_lem_82 h_norm_le_hyp_128
  have hps : primeSum (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := h_le_hyp_13786
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos h_lt_hyp_96 h_step_hyp_33564),
      Real.log_mul h_lt_hyp_96.ne' h_step_hyp_33564.ne'] at h
    rw [hK]; linarith only [h, h_le_hyp_8162]
  rw [matrix_linear_eq_lem_8968, sub_zero] at hb
  exact CoreArithmeticNs2570.abelian_heights_le_of_abs_lem hap hS0 hps h_eq_hyp_6070
    (by linarith only [hb, h_le_hyp_3772, hlg, val_fld_5594])

end Arithmetic2.MilnorWood.ArtinGaloisNs490
