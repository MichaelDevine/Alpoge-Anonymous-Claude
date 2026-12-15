import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs768CoreArithmeticNs3798

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs16
open Polynomial

theorem norm_le_of_coeff_abs_lem {R : ℕ} {P : ℤ[X]} (P0 : P ≠ 0) (CoreArithmeticNs3006 : ∀ i, |P.coeff i| ≤ R) {z : ℂ}
    (hz : aeval z P = 0) : ‖z‖ ≤ R + 1 := by
  have CoreArithmeticNs3418 : P.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 P0
  have hr : (P.map (algebraMap ℤ ℂ)).IsRoot z := by rw [IsRoot, eval_map, ← aeval_def]; exact hz
  have h := hr.norm_lt_cauchyBound CoreArithmeticNs3418
  have hs : (Finset.range (P.map (algebraMap ℤ ℂ)).natDegree).sup (fun k => ‖(P.map (algebraMap ℤ ℂ)).coeff k‖₊) ≤ (R : NNReal) :=
    Finset.sup_le fun k _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coeff_map, algebraMap_int_eq, eq_intCast, NNReal.coe_natCast, Complex.norm_intCast]
      exact_mod_cast CoreArithmeticNs3006 k
  have hl : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, leadingCoeff_map_of_injective (RingHom.injective_int _), algebraMap_int_eq,
      eq_intCast, NNReal.coe_one, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 P0)
  have hc : cauchyBound (P.map (algebraMap ℤ ℂ)) ≤ R + 1 := by
    unfold cauchyBound
    exact add_le_add ((div_le_self (by positivity) hl).trans hs) le_rfl
  have := NNReal.coe_le_coe.2 (h.trans_le hc).le
  rw [coe_nnnorm] at this
  simpa using this

theorem linear_recurrence_eq_lem_740 (O : ValuationSubring ℂ) (p : ℤ[X]) (x : O) :
    (((p.map (Int.castRingHom O)).eval x : O) : ℂ) = aeval (x : ℂ) p := by
  rw [eval_map, aeval_def, algebraMap_int_eq]
  have := Polynomial.hom_eval₂ p (Int.castRingHom O) O.subtype x
  rw [RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom ℂ)] at this
  exact this

theorem linear_recurrence_eq_lem_668 : IsFinrankValExistsPred4 := by
  intro ζ R hR hi matrix_linear_ne_zero_lem_686
  obtain ⟨P, P0, MatrixLinearNs1610, CoreArithmeticNs3006, CoreArithmeticNs2170⟩ := matrix_linear_ne_zero_lem_686
  have hR1 : 1 ≤ R := le_trans (by norm_num) (show 65536 ≤ R from hR)
  have artinGaloisDef_1108 : (minpoly ℤ ζ).Monic := minpoly.monic hi
  have h_dvd_hyp_46 : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hi CoreArithmeticNs2170
  have tac_step_4 : (minpoly ℤ ζ).natDegree ≤ R := (Polynomial.natDegree_le_of_dvd h_dvd_hyp_46 P0).trans MatrixLinearNs1610
  have mvpoly_poly_norm_lt_lem_6 : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hi
  have h_step_hyp_55700 : ∀ z : ℂ, aeval z (minpoly ℤ ζ) = 0 → ‖z‖ ≤ R + 1 := fun z hz =>
    norm_le_of_coeff_abs_lem P0 CoreArithmeticNs3006 (by obtain ⟨q, hq⟩ := h_dvd_hyp_46; rw [hq, map_mul, hz, zero_mul])
  have gc : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R : ℕ) : ℤ) := by
    intro i
    have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := R + 1) i artinGaloisDef_1108 (IsAlgClosed.splits _) (fun z hz => h_step_hyp_55700 z (by
      rw [mem_roots (map_monic_ne_zero artinGaloisDef_1108), IsRoot, eval_map, ← aeval_def] at hz; exact hz))
    rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
    have h2 : ((R : ℝ) + 1) ^ ((minpoly ℤ ζ).natDegree - i) * ((minpoly ℤ ζ).natDegree.choose i : ℝ) ≤
        (((R + 1) ^ R * 2 ^ R : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos tac_step_4)) (by positivity) (by positivity)
    have h3 := h.trans h2
    exact_mod_cast h3
  have hB1 : 1 ≤ (R + 1) ^ R * 2 ^ R * R := Nat.mul_pos (by positivity) hR1
  have abs_le_lem_1738 : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := fun i => (gc i).trans (by
    exact_mod_cast Nat.le_mul_of_pos_right _ hR1)
  have abs_le_lem_456 : ∀ i, |(derivative (minpoly ℤ ζ)).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := by
    intro i
    rw [coeff_derivative]
    by_cases h : i + 1 ≤ (minpoly ℤ ζ).natDegree
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)]
      have := gc (i + 1)
      push_cast at this ⊢
      exact mul_le_mul this (by exact_mod_cast h.trans tac_step_4) (by positivity) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]; positivity
  have CombinatoricsGraphNs460 : |(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| ≤
      (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree)
      (x := (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ)) (fun i j => by
        rw [AbsoluteValue.abs_apply]
        unfold sylvester
        rw [Matrix.of_apply]
        induction j using Fin.addCases with
        | left j => rw [Fin.addCases_left]; split_ifs; exacts [abs_le_lem_456 _, by rw [abs_zero]; positivity]
        | right j => rw [Fin.addCases_right]; split_ifs; exacts [abs_le_lem_1738 _, by rw [abs_zero]; positivity])
    rw [Fintype.card_fin, AbsoluteValue.abs_apply] at h
    have hc : (minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree ≤ 2 * R := by
      have := natDegree_derivative_le (minpoly ℤ ζ); omega
    refine h.trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by exact_mod_cast hB1) hc)
      (by positivity) (by positivity)
  have CoreArithmeticNs646 : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) ≠ 0 := by
    intro h0
    have hQ := congrArg (Int.castRingHom ℚ) h0
    rw [← resultant_map_map, map_zero] at hQ
    have e1 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (minpoly ℤ ζ)
    have e2 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (derivative (minpoly ℤ ζ))
    have hs : ((minpoly ℤ ζ).map (Int.castRingHom ℚ)).Separable := by
      rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
      exact (minpoly.irreducible (hi.tower_top (A := ℚ))).separable
    rw [← e1, ← e2] at hQ
    rw [← derivative_map] at hQ
    exact resultant_ne_zero (R := ℚ) _ _ hs hQ

  have cpos : 0 < ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs := Int.natAbs_pos.2 CoreArithmeticNs646
  refine ⟨((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1), ?_, Nat.mul_pos cpos (Nat.succ_pos R), ?_, ?_, ?_⟩
  ·
    have h_exists_hyp_264 : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs ≤
        (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) := by
      have : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℤ) ≤
          (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact CombinatoricsGraphNs460
      exact_mod_cast this
    have convexMeasureDef_642 : CoreArithmeticNs1418.Le 0 R R := CoreArithmeticNs1418.Le.coreArithmeticDef_56 le_rfl
    have l1 : CoreArithmeticNs1418.Le 1 R (R + 1) := convexMeasureDef_642.add (CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 (by norm_num))
    have h_eq_hyp_7364 : CoreArithmeticNs1418.Le 3 R ((R + 1) ^ R) := l1.pow (convexMeasureDef_642.mono (by norm_num))
    have h_eq_hyp_3890 : CoreArithmeticNs1418.Le 3 R (2 ^ R) := (CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 (j := 1) (by norm_num)).pow (convexMeasureDef_642.mono (by norm_num))
    have core_arithmetic_le_lem_6338 : CoreArithmeticNs1418.Le 5 R ((R + 1) ^ R * 2 ^ R * R) := (h_eq_hyp_7364.mul h_eq_hyp_3890).mul (convexMeasureDef_642.mono (by norm_num))
    have h_eq_hyp_8362 : CoreArithmeticNs1418.Le 1 R (2 * R) := (CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 (j := 0) (by norm_num)).mul convexMeasureDef_642
    have core_arithmetic_le_lem_1406 : CoreArithmeticNs1418.Le 7 R (((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := core_arithmetic_le_lem_6338.pow (h_eq_hyp_8362.mono (by norm_num))
    have h_dvd_hyp_108 : CoreArithmeticNs1418.Le 8 R ((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := (h_eq_hyp_8362.core_arithmetic_eq_lem_178.mono (by norm_num)).mul core_arithmetic_le_lem_1406
    have val_fld_3436 := h_dvd_hyp_108.mul (l1.mono (by norm_num))
    calc _ ≤ (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) * (R + 1) := Nat.mul_le_mul_right _ h_exists_hyp_264
      _ ≤ CoreArithmeticNs1418.absDef_436 9 R := val_fld_3436 (by exact hR)
      _ ≤ CoreArithmeticNs1418.absDef_436 R R := CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (le_trans (by norm_num) (show 65536 ≤ R from hR)) R
      _ = CoreArithmeticNs1418.E 1 R := rfl
      _ ≤ CoreArithmeticNs1418.E 5 R := CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R
  ·
    refine ⟨hi, fun σ => ?_⟩
    have hz : aeval (σ ζ) P = 0 := by
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ P
      rw [CoreArithmeticNs2170, map_zero] at this; exact this
    calc ‖σ ζ‖ ≤ R + 1 := norm_le_of_coeff_abs_lem P0 CoreArithmeticNs3006 hz
      _ ≤ ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (R + 1) cpos
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  ·
    intro O σ core_arithmetic_eq_lem_15176 hI
    by_contra coeff_ne_zero_of_val_lem
    have h_mem_hyp_3624 : ζ ∈ O := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 O hi
    have hb : IsIntegral ℤ (σ ζ) := hi.map (σ : ℂ →+* ℂ).toIntAlgHom
    have hbO : σ ζ ∈ O := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 O hb
    have hlt := hI ζ (hi.tower_top (A := ℚ)).isAlgebraic h_mem_hyp_3624
    have h_step_hyp_53398 : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨ζ, h_mem_hyp_3624⟩ = 0 :=
      Subtype.ext (by rw [linear_recurrence_eq_lem_740]; exact minpoly.aeval ℤ ζ)
    have gb : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨σ ζ, hbO⟩ = 0 := Subtype.ext (by
      rw [linear_recurrence_eq_lem_740]
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ (minpoly ℤ ζ)
      rw [minpoly.aeval, map_zero] at this; exact this)
    have hfac := mul_divByMonic_eq_iff_isRoot.2 h_step_hyp_53398
    have h_tendsto_hyp_68 : (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_mem_hyp_3624⟩)).eval ⟨σ ζ, hbO⟩ = 0 := by
      have := congrArg (eval ⟨σ ζ, hbO⟩) hfac
      rw [eval_mul, eval_sub, eval_X, eval_C, gb] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => coeff_ne_zero_of_val_lem (congrArg Subtype.val e))
    have diff_deriv_eq_lem_12 : (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, h_mem_hyp_3624⟩ =
        (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_mem_hyp_3624⟩)).eval ⟨ζ, h_mem_hyp_3624⟩ := by
      conv_lhs => rw [← hfac]
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, sub_self, zero_mul, add_zero]
    obtain ⟨w, hw⟩ : (⟨ζ, h_mem_hyp_3624⟩ - ⟨σ ζ, hbO⟩ : O) ∣ (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, h_mem_hyp_3624⟩ := by
      rw [diff_deriv_eq_lem_12]
      have := sub_dvd_eval_sub (⟨ζ, h_mem_hyp_3624⟩ : O) ⟨σ ζ, hbO⟩ (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_mem_hyp_3624⟩))
      rwa [h_tendsto_hyp_68, sub_zero] at this
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (f := minpoly ℤ ζ) (g := derivative (minpoly ℤ ζ))
      (m := (minpoly ℤ ζ).natDegree) (n := (derivative (minpoly ℤ ζ)).natDegree) (hf := le_rfl) (hg := le_rfl) (H := Or.inl mvpoly_poly_norm_lt_lem_6.ne')
    have hO := congrArg (fun F => (F.map (Int.castRingHom O)).eval (⟨ζ, h_mem_hyp_3624⟩ : O)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C, eval_C] at hO
    rw [h_step_hyp_53398, zero_mul, zero_add, ← derivative_map, hw] at hO
    have hD : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) =
        (ζ - σ ζ) * ((w * (q.map (Int.castRingHom O)).eval ⟨ζ, h_mem_hyp_3624⟩ : O) : ℂ) := by
      have h1 := congrArg Subtype.val hO
      have e2 : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : O) : ℂ) =
          (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by simp
      rw [eq_intCast, e2] at h1
      rw [← h1]
      exact congrArg Subtype.val (mul_assoc _ _ _)
    have zmodPrimeDef_10 : O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) < 1 := by
      rw [hD, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one _)) ?_
      rw [Valuation.map_sub_swap]; exact hlt
    have vA : O.valuation ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
        O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by
      have e : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
          ((|(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| : ℤ) : ℂ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      rw [e]
      rcases abs_choice ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))) with h | h
      · rw [h]
      · rw [h, Int.cast_neg, Valuation.map_neg]
    have polynomialRingsDef_562 : O.valuation (((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ)) : ℂ) < 1 := by
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O _))) (vA ▸ zmodPrimeDef_10)
    exact absurd core_arithmetic_eq_lem_15176 (ne_of_lt polynomialRingsDef_562)
  ·
    intro k _
    obtain ⟨k', hk', a, b, c⟩ := PureShimura.H.U.finrank_card_exists_of_mvpoly_poly_lem k (κ := Empty) (ι := Unit) (p := (minpoly ℤ ζ).map MvPolynomial.C)
      (artinGaloisDef_1108.map _) (u := (Empty.elim : Empty → ℂ)) (fun i => i.elim) (a := fun _ => ζ) (fun _ => by
        rw [Polynomial.eval₂_map, RingHom.ext_int ((MatrixLinearNs2372.CurveReduction.mvpolyPolyDef_146 (Empty.elim : Empty → ℂ)).comp MvPolynomial.C) (algebraMap ℤ ℂ),
          ← aeval_def]
        exact minpoly.aeval ℤ ζ)
    rw [Fintype.card_unit, pow_one, natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)] at c
    refine ⟨k', hk', a, b (), c.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact tac_step_4.trans ((Nat.le_succ R).trans (Nat.le_mul_of_pos_left (R + 1) cpos))

end PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs16
