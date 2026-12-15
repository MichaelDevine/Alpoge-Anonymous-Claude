module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExistsPred56
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois842
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum290
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart9
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEq190
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SqrtCardSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogSqrtLePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.ConvexMeasureNs2138

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_1454 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : IsLogExistsPred56 L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ h_step_hyp_14172 hq hlq h_sum_eq_hyp_14
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.finrank_card_le_lem_2
  rw [← hdc] at h_step_hyp_14172 h_sum_eq_hyp_14 ⊢
  set d := Fintype.card w.D with h_abs_hyp_130
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.artinGaloisDef_1328 ^ 10 ≤ S := hR.2.2
  have hIn : w.ArtinGaloisNs846 ω := hR.2.1
  have hc1 : 100 ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := w.card_le_lem_8
  have h_finrank_le_hyp_120 : (d : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hD : 0 < d := core_arithmetic_eq_lem_3242
  have val_fld_2704 : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) h_sum_eq_hyp_14
    omega
  have h_mem_hyp_2592 : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_step_hyp_14350 : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have h_mem_hyp_2608 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have h_le_hyp_11368 : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast h_mem_hyp_2592
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ h_le_hyp_11368 (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := h_step_hyp_14172.matrixLinearDef_14 with hT
  have h_step_hyp_25912 := h_step_hyp_14172.1
  refine ⟨T.V β N', T.artin_galois_prop_lem_952 β h_mem_hyp_2592 hN2 hS1 val_fld_2704 hIn h_step_hyp_25912 (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk core_arithmetic_eq_lem_17526 val_fld_2436 hBS hn om hom hle core_arithmetic_exists_lem_630 _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.artin_galois_prop_of_card_lem_50 hS hc hc1 core_arithmetic_eq_lem_3242 h_finrank_le_hyp_120 ht hk core_arithmetic_eq_lem_17526 (h_step_hyp_25912 P hP).1 (h_step_hyp_25912 P hP).2 hq' h_step_hyp_14350
  obtain ⟨-, ⟨h_le_hyp_1782, h_le_hyp_1824, -, h3, -, h_lt_hyp_424, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast val_fld_2436
  have he0 : 0 < e := by positivity
  have h_lt_hyp_2108 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : MeasurableStruct6 t ((k : ℝ) * t) e S k i₀ n om :=
    { convex_measure_le_lem_750 := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      log_abs_sum_mem_lem_4 := rfl
      polynomial_rings_lt_lem_40 := he0
      tot_deg_le_lem_36 := h_lt_hyp_2108
      prop_fld_2204 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      convex_measure_eq_lem_2594 := hom
      matrix_linear_le_lem_2158 := hle
      prop_fld_1300 := core_arithmetic_exists_lem_630 }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_step_hyp_25912 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.cardDef_12 Y N' := by
    unfold CombinatoricsGraphNs232.cardDef_12
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)) ∧ w.CombinatoricsGraphNs150 P n (tau_2 S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I)],
        Nonempty (GeneralPosition.ZmodStruct52 (w.sys P (h7 P hP)) n (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.artinGaloisDef_768 Y N') (Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I) (T.IsPrimeCardZmodLePred β P n (w.artinGaloisDef_842 Y S) k)
          (w.IsAbsEventuallyPred10 β (H' := w.artinGaloisDef_842 Y S)) (w.galoisPrimeDef_2 β (H' := w.artinGaloisDef_842 Y S)) (T.primeZmodPrimeDef_4 β P (H' := w.artinGaloisDef_842 Y S))
          (T.idealIdealDef P n) (T.ConvexMeasureSitesNs β N') (CoreArithmeticNs2884.sqrt_le_lem_166 S k) (1 / k) (S⁻¹ ^ 30) S (w.logDef_14 S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.IsCardLePred22 Y S) (1 / (w.artinGaloisDef_842 Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, core_arithmetic_eq_lem_1284, prop_fld_1940, h_step_hyp_43490, -, diff_on_diff_exists_lem_8⟩, ⟨h_le_hyp_12766, -, h_eq_hyp_4536, h_eq_hyp_9622, h_le_hyp_12056, -, hζ'⟩, -,
      ⟨h_dvd_hyp_62, hQ, -, h_le_hyp_3114, h_mem_hyp_1942, -, h_le_hyp_5570, -⟩, ⟨val_fld_4128, h_eq_hyp_4688, hδ1, -⟩, ⟨h_step_hyp_21172, matrix_linear_eq_lem_13028⟩, -⟩ := num P hP
    have h_step_hyp_31808 := (h_step_hyp_25912 P hP).1
    have h_eq_hyp_7324 : (P : ℕ) ≤ 2 * Y := by
      have h1 := (h_step_hyp_25912 P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have h_mem_hyp_2608 : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, h_step_hyp_57612, -, h_step_hyp_29080⟩ := T.prime_exists_lem_16 β h_mem_hyp_2592 hN2 (hIn hP) h_step_hyp_31808 h_dvd_hyp_62
    have h_step_hyp_32250 : MatrixLinearNs1134 (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact core_arithmetic_iff_lem_186.2 h_step_hyp_57612
    have h_step_hyp_4904 : w.CombinatoricsGraphNs150 P n (CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N') E (T.V β N') :=
      ⟨h_step_hyp_32250, fun α => by unfold CoreArithmeticNs2884.IsPrimeSumPrimeLePred; exact_mod_cast h_step_hyp_29080 α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have artin_galois_ne_lem_14 := T.artin_galois_prop_of_zmod_lem β hIn hP hn1 h_step_hyp_4904
    have hτ1 : w.cardDef_68 S P n Y N' ≤ 1 :=
      h_le_hyp_5570.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have h_step_hyp_16176 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) diff_on_diff_exists_lem_8
    have hL := T.artin_galois_prop_of_prime_card_lem_22 β (k := k) hIn hP hn1 h_mem_hyp_2592 hN2 h_step_hyp_31808 h_eq_hyp_7324 hQ hS hc hc1 h_finrank_le_hyp_120 hζ' h_step_hyp_4904 hτ1 h_le_hyp_12766 h_eq_hyp_9622 h_le_hyp_12056
      (by omega) h_step_hyp_16176
    obtain ⟨hcard, -⟩ := T.zmod_prop_of_prime_card_lem_2 β P n (w.artinGaloisDef_842 Y S) k (by omega)
    have h_le_hyp_9538 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (IsPrimeLePred116 (w.artinGaloisDef_768 Y N'))) + 1 ≤ S := by
      have h1 := (log_sqrt_le_lem_22 (w.core P).W' h_mem_hyp_2592 hM2).1
      change norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (IsPrimeLePred116 (AnalyticZeroFree.coreArithmeticDef_112 Y (w.cardDef_12 Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) diff_on_diff_exists_lem_8
    refine ⟨E, h_step_hyp_57612, ⟨h_step_hyp_32250, fun α => (h_step_hyp_4904.2 α).trans h_mem_hyp_1942⟩, ?_⟩
    exact GeneralPosition.convex_measure_prop_of_zmod_lem_22 (w.sys P (h7 P hP)) w.matrix_linear_mem_lem_64 hyps (core_arithmetic_iff_lem_186.1 artin_galois_ne_lem_14.1)
      (fun i => T.artin_galois_prop_lem_92 β h_mem_hyp_2592 hN2 i) artin_galois_ne_lem_14 hL hcard hS1 hnS hnp h_le_hyp_9538 core_arithmetic_eq_lem_1284 (matrix_linear_eq_lem_13028.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) h_step_hyp_21172 prop_fld_1940 h_step_hyp_43490 h_le_hyp_3114 val_fld_4128 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) h_eq_hyp_4688 hδ1
      (by positivity)
  choose E h_step_hyp_57612 h_log_le_hyp_294 hI using hex
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I)],
        Nonempty (GeneralPosition.ZmodStruct52 (w.sys P (h7 P hP)) n (E P hP 0) (T.primeZmodPrimeDef_2 P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.artinGaloisDef_768 Y N') (Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I) (T.IsPrimeCardZmodLePred β P n (w.artinGaloisDef_842 Y S) k)
          (w.IsAbsEventuallyPred10 β (H' := w.artinGaloisDef_842 Y S)) (w.galoisPrimeDef_2 β (H' := w.artinGaloisDef_842 Y S)) (T.primeZmodPrimeDef_4 β P (H' := w.artinGaloisDef_842 Y S))
          (T.idealIdealDef P n) (T.ConvexMeasureSitesNs β N') (CoreArithmeticNs2884.sqrt_le_lem_166 S k) (1 / k) (S⁻¹ ^ 30) S (w.logDef_14 S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.IsCardLePred22 Y S) (1 / (w.artinGaloisDef_842 Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, h_step_hyp_18658⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  haveI : Finite (Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I) := Lift.convex_measure_eq_lem_994 _ _
  letI : Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have h_step_hyp_7268 := T.artin_galois_le_of_card_lem_10 β hc1 h_finrank_le_hyp_120 hζ hS h3 h_lt_hyp_424
  have h_mem_hyp_2456 := T.artin_galois_ne_zero_of_card_lem β hc1 h_finrank_le_hyp_120 hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) × Lift.convexMeasureDef_714 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) I, inferInstance,
    ⟨w.IsMatrixLePred34 h_le_hyp_1824⟩, T.logSqrtCardDef β N' t (1 / 2 + e.toNNReal) h_mem_hyp_2592 hN2 hD h_le_hyp_1824 hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_step_hyp_18658 P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨h_sqrt_hyp_54, h_step_hyp_2050⟩⟩ := num P hP
  have hs := ArtinGaloisNs1626.artin_galois_prop_of_galois_prime_lem_2 T β (h7 P hP) hIn hP hn1 (h_step_hyp_57612 P hP) F h_mem_hyp_2592 hN2 hD h_le_hyp_1824 hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456
    h_sqrt_hyp_54 h_step_hyp_2050 hS1
  exact ⟨hs.1, E P hP, h_log_le_hyp_294 P hP, hs.2⟩

end AnalyticZeroFree.Field.Quantitative
