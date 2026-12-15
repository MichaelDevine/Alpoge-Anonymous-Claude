import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156Part2
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticLePart3
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticLePart4
import Proofs.WittSubspace.WittSubspaceNs82WittSumLe1502
import Proofs.WittSubspace.WittSubspaceNs82PolynomialRingsEq
import Proofs.WittSubspace.PolynomialRingsNs232PolynomialRingsLt
import Proofs.PolynomialRings.PolynomialRingsNs232DegreeInj40Part2
import Proofs.WittSubspace.Data2IdealNormIdealPart2
import Proofs.MatrixLinear.WittSubspaceNs1056MatrixLinearEqPart3
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmetic2116
import Proofs.WittSubspace.CoreArithmeticNs156Prime130Part2
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82 PolynomialRingsNs232

private def polynomialRingsDef_520 (q r : ℕ) (h o A J c : ℝ) (x : MvpolyPolyStruct418 r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem polynomial_rings_eq_lem_5174 (q r : ℕ) (h o A J c : ℝ) :
    polynomialRingsDef_520 q r h o A J c ∘ mvpolyPolyAbsDef_48 r = wittSubspaceDef_794 q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [polynomialRingsDef_520, wittSubspaceDef_794, mvpolyPolyAbsDef_48]
  · simp [polynomialRingsDef_520, wittSubspaceDef_794, mvpolyPolyAbsDef_48]

private theorem polynomial_rings_le_lem_1936 {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : MvpolyPolyStruct418 r → ℝ}
    (ho : 0 ≤ o)
    (h_le_hyp_10100 : o ≤ h) (hA : 0 ≤ A) (h_le_hyp_10526 : A ≤ q * h + o) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (core_arithmetic_eq_lem_7230 : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : MvpolyPolyStruct418 r) :
    ℓ x ≤ polynomialRingsDef_520 q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      polynomialRingsDef_520 q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ polynomialRingsDef_520 q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans h_le_hyp_10100
  have h_le_hyp_5456 : 0 ≤ q * h := mul_nonneg hq hh
  have h_le_hyp_8098 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold polynomialRingsDef_520
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ h_lt_hyp_1466]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') h_lt_hyp_1466.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
      exact hc
    · rw [div_le_iff₀ h_lt_hyp_1466]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact core_arithmetic_eq_lem_7230 x, ?_, by positivity⟩
    rw [div_le_iff₀ h_lt_hyp_1466]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem polynomial_rings_prop_lem_88 {e₀ : ℕ} (he : 1 ≤ e₀) (h_finite_hyp_38 : MvpolyPolyExpStruct) (B : ℕ → ℕ) (s : ℕ)
    (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (h_eq_hyp_6184 : IsPrimeEqPred40 q s supp_coeff_eq_lem_2 kf) (hB : IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsWittSubspaceNeZeroPred20 F ι κ) e₀
        (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q n) + 1)
      (max (wittSubspaceDef_336 q n ^ 2 + 11) (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q n) + 1)) B) :
    MvpolyPolyExpStruct2 q (1 / (n + 1)) e₀ (polynomialRingsDef_354 B s supp_coeff_eq_lem_2 kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy h_step_hyp_7972
  by_contra hcon
  unfold polynomialRingsDef_354 polynomialRingsDef_208 at h_step_hyp_7972
  obtain ⟨hgk, -, h_step_hyp_51584, core_arithmetic_eq_lem_1694, artin_galois_eq_lem_782, IsPolyCoeffNatDegLePred6, norm_le_lem_480, h_mem_hyp_1610, h_le_hyp_7752⟩ :=
    core_arithmetic_le_lem_840 s (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q n)) (kf (wittSubspaceDef_312 s q n)) 1 q n le_rfl hq
  set l := wittSubspaceDef_312 s q n
  set m := supp_coeff_eq_lem_2 l
  set κ := kf l
  set r := wittSubspaceDef_336 q n
  set k := matrixLinearDef_290 s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * wittSubspaceDef_772 q s l m + 9 + Q) + Q with hΦ
  set hgt := AbcStatement.ht ((a : F) / b)
  set N := IsMvpolyPolyPrimeSpectrumLtPred q G a b
  set o := finrankLogDef_2 q r F H
  obtain ⟨h_step_hyp_14068, hmono, -, deriv_coeff_nat_deg_le_lem_6, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg core_arithmetic_eq_lem_3242]
  have h_le_hyp_10214 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + discrFinrankLogDef_4 F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h_step_hyp_26980 : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + discrFinrankLogDef_4 F)) := rfl
  have h_le_hyp_1830 : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + discrFinrankLogDef_4 F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [h_step_hyp_26980]
    linarith
  have h_finrank_le_hyp_52 := deriv_coeff_nat_deg_le_lem_6 Φ 1 he
  have h_eq_hyp_8904 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * wittSubspaceDef_772 q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_mem_hyp_4078 : (0 : ℝ) ≤ wittSubspaceDef_772 q s l m := Nat.cast_nonneg _
  have h_le_hyp_14208 : (3 * (wittSubspaceDef_772 q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + discrFinrankLogDef_4 F) =
        (3 * (wittSubspaceDef_772 q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + discrFinrankLogDef_4 F)) := by
      rw [h_eq_hyp_8904, h_step_hyp_26980]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + discrFinrankLogDef_4 F)) :=
      mul_nonneg h_ne_zero_hyp_604 (by linarith)
    linarith
  have h_le_hyp_3724 : artinGaloisDef_40 e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have h_le_hyp_1724 : 0 ≤ o := by linarith
  have h_le_hyp_10100 : o ≤ hgt := (le_mul_of_one_le_left h_le_hyp_1724 (by linarith)).trans h_le_hyp_14208
  have h_le_hyp_11388 : (3 * (wittSubspaceDef_772 q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_1724).trans h_le_hyp_14208
  have h_le_hyp_1082 : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_1724).trans h_le_hyp_14208
  have infPlaceFinPlaceDiscrDef : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := h_finite_hyp_38 F q r (wittSubspaceDef_242 q m) G H a b norm_le_lem_480 hG hH hHG hb hy h_le_hyp_10100
  set G' := mvpolyPolyMvpolyDef_28 j G
  replace fd : MvpolyPolyStruct354 q r (wittSubspaceDef_242 q m) G' hgt N A o z s₀ n₀ M := fd
  have h_step_hyp_59874 : G'.IsHomogeneous q := (polynomial_rings_eq_lem_5218 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨h_step_hyp_61374, u₀, w₀, h_step_hyp_52592, h_step_hyp_22856, h_step_hyp_61182⟩ :=
      polynomial_rings_eq_lem_4654 F q j G o (by omega) hG hsq fd.lead h_le_hyp_1724 fd.witt_subspace_prop_of_exp_tot_deg_lem.2.2.2
  set J := wittSubspaceDef_702 1 q m hgt with matrix_eq_zero_lem_168
  have h_step_hyp_48280 : J = 10 * (2 * (wittSubspaceDef_242 q m : ℝ) + 9 * q) * hgt := by
    rw [matrix_eq_zero_lem_168, wittSubspaceDef_702]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ wittSubspaceDef_242 q m := Nat.cast_nonneg _
  have h_le_hyp_8098 : 0 ≤ (wittSubspaceDef_242 q m : ℝ) * hgt := mul_nonneg hK0 infPlaceFinPlaceDiscrDef.le
  have h_le_hyp_5456 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' infPlaceFinPlaceDiscrDef.le
  have h_lt_hyp_1466 : 0 < J := by rw [h_step_hyp_48280]; positivity
  have h_step_hyp_806 : 8 * (((wittSubspaceDef_242 q m : ℝ) + q + 1) * hgt) ≤ J := by rw [h_step_hyp_48280]; linarith
  have h_le_hyp_1924 : 90 * q * hgt ≤ J := by rw [h_step_hyp_48280]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((wittSubspaceDef_242 q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := polynomialRingsDef_520 q r hgt o A J c
  have hwt := polynomial_rings_le_lem_1936 (K := wittSubspaceDef_242 q m) (ℓ := fun x => logHeightFinrankDef_2 (z x))
      (by omega : 1 ≤ r) h_le_hyp_1724 h_le_hyp_10100
    fd.range.1 fd.range.2 h_lt_hyp_1466 h_step_hyp_806 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have h_step_hyp_1286 : τ ∘ mvpolyPolyAbsDef_48 r = wittSubspaceDef_794 q r hgt o A J (fun _ => c) :=
      polynomial_rings_eq_lem_5174 q r hgt o A J c
  set γ := absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨matrixLinearDef_936, g1⟩ := core_arithmetic_lt_lem_654 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq infPlaceFinPlaceDiscrDef h_le_hyp_1724
    (by rw [Nat.cast_one, mul_one]; exact h_le_hyp_11388) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, coreArithmeticDef_2204⟩ := core_arithmetic_exists_lem_362 1 q n s m κ hgt o A (fun _ => c) le_rfl hq infPlaceFinPlaceDiscrDef h_le_hyp_1724
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_1724).trans h_le_hyp_14208)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← h_step_hyp_1286] at matrixLinearDef_936 g1 g2 coreArithmeticDef_2204
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul norm_le_lem_480 norm_le_lem_480
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at IsPolyCoeffNatDegLePred6
    omega
  have hC := hB F (MvpolyPolyStruct418 r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard artin_galois_eq_lem_782)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_step_hyp_53892 : ∀ x, logHeightFinrankDef_2 (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have h_step_hyp_30148 : ∀ i, IsMvpolyPolySubmoduleLePred6 k Q J (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) G' s₀ n₀ M i) ∧
      eval z (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := abelianHeightsDef_400 F q r
        (wittSubspaceDef_242 q m) G' s₀ n₀ M o norm_le_lem_480 h_step_hyp_59874 h_le_hyp_1724 fd.witt_subspace_prop_of_exp_tot_deg_lem.2.2.2 fd.witt_subspace_prop_of_exp_tot_deg_lem.1 fd.witt_subspace_prop_of_exp_tot_deg_lem.2.1
      fd.witt_subspace_prop_of_exp_tot_deg_lem.2.2.1 i
    refine ⟨⟨d1.trans IsPolyCoeffNatDegLePred6, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) h_ne_zero_hyp_604
    linarith
  have h_mem_hyp_1966 : ∀ i < 2, mvpolyPolyAbsDef_62 q s l m κ i ≤ k ∧ z (mvpolyPolyAbsDef_64 r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ mvpolyPolyAbsDef_62 q s l m κ i * (logNorm (z (mvpolyPolyAbsDef_64 r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((wittSubspaceDef_242 q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          logNorm (z (mvpolyPolyAbsDef_64 r 0)) := by
        have h_eq_hyp_1620 : (wittSubspaceDef_242 q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            logNorm (z (.inl 7)) :=
          fd.wittSubspaceDef_534
        show _ ≤ logNorm (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, matrixLinearDef_936,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h_lt_hyp_1466.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ logNorm (z (mvpolyPolyAbsDef_64 r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        coreArithmeticDef_2204.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h_lt_hyp_1466.le)
            (Nat.cast_nonneg _))⟩
  have h_step_hyp_486 : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_step_hyp_61374 ≠ 0 := by
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) matrix_linear_eq_lem_9940) matrix_linear_eq_lem_662)
        fd.lead) h_step_hyp_52592
  have h_step_hyp_32494 : logNorm (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_step_hyp_61374) ≤ k * J := by
    have e0 := (core_arithmetic_eq_lem_19088 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_step_hyp_61374) 1).2
    have e1 := (core_arithmetic_eq_lem_19088 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') h_step_hyp_61374).1
    have e2 := (core_arithmetic_eq_lem_19088 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have matrix_linear_eq_lem_9940 := (core_arithmetic_eq_lem_19088 F (s₀ * n₀ * M) (z (.inl 0))).1
    have matrix_linear_eq_lem_662 := (core_arithmetic_eq_lem_19088 F (s₀ * n₀) M).1
    have matrix_linear_eq_lem_8308 := (core_arithmetic_eq_lem_19088 F s₀ n₀).1
    have hs0 : logHeightFinrankDef_2 s₀ ≤ o := (le_mul_of_one_le_left (log_height_ne_zero_lem_4 _) hr1).trans fd.witt_subspace_prop_of_exp_tot_deg_lem.1
    have matrix_linear_le_lem_662 : logHeightFinrankDef_2 (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from WittSubspaceNs706.coeff_eq_of_mvpoly_poly_lem_312 h_step_hyp_59874]
      exact fd.witt_subspace_prop_of_exp_tot_deg_lem.2.2.2 _
    have h_le_hyp_484 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have norm_le_lem_540 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right h_le_hyp_484 h_lt_hyp_1466.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left h_le_hyp_1924 (by positivity)
    have matrix_linear_le_lem_2088 : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right norm_le_lem_540 infPlaceFinPlaceDiscrDef.le
    have matrix_linear_lt_lem_352 : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.witt_subspace_prop_of_exp_tot_deg_lem.2.1, fd.witt_subspace_prop_of_exp_tot_deg_lem.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, h_mvpoly_poly_eq_hyp_48, hkp, h_step_hyp_14332⟩ := hC z (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) G' s₀ n₀ M) (mvpolyPolyAbsDef_64 r)
    (mvpolyPolyAbsDef_62 q s l m κ) τ γ _ h_step_hyp_53892 h_step_hyp_30148 h_mem_hyp_1966 h_step_hyp_486 h_step_hyp_32494
  simp only [map_mul, IsUnit.mul_iff] at h_mvpoly_poly_eq_hyp_48
  obtain ⟨⟨⟨⟨⟨us, un⟩, IsArtinGaloisEventuallyPred10⟩, matrixLinearDef_96⟩, h_eq_hyp_3690⟩, h_step_hyp_35348⟩ := h_mvpoly_poly_eq_hyp_48
  obtain ⟨θ, hθ, h_step_hyp_40124⟩ := polynomial_rings_eq_lem_7088 F p σ q G' h_step_hyp_61374 u₀ w₀ (by omega) h_step_hyp_59874 h_step_hyp_22856 h_eq_hyp_3690 h_step_hyp_35348
  obtain ⟨E, hE⟩ := WittSubspaceNs1056.core_arithmetic_eq_lem_24512 q s l m κ r k (h_eq_hyp_6184 l) (by omega) norm_le_lem_480 h_mem_hyp_1610 le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) h_eq_hyp_3690 hθ us un IsArtinGaloisEventuallyPred10 τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) G' s₀ n₀ M i)) =
      mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) (mvpolyPolyProdDef_22 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [polynomial_rings_lt_lem_162, h_step_hyp_40124]
  rw [← hρ] at hE
  exact witt_subspace_exists_lem_66 p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) matrixLinearDef_96 (h_step_hyp_14332 _ hE)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
