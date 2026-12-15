module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois842
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart9
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEq190

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1626
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

theorem sqrt_card_sum_le_lem_12 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem artin_galois_prop_of_galois_prime_lem_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ}
    {ζ : ℝ} (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)))
    {G : Subgroup convexMeasureDef_312} [Fintype G] {ε₁ δ' δ η h_eq_hyp_66 ζ' : ℝ}
    (F : GeneralPosition.ZmodStruct52 (w.sys P h7) n (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.artinGaloisDef_768 Y N') G
      (T.IsPrimeCardZmodLePred β P n (w.artinGaloisDef_842 Y S) k) (w.IsAbsEventuallyPred10 β (H' := w.artinGaloisDef_842 Y S)) (w.galoisPrimeDef_2 β (H' := w.artinGaloisDef_842 Y S))
      (T.primeZmodPrimeDef_4 β P (H' := w.artinGaloisDef_842 Y S)) (T.idealIdealDef P n) (T.ConvexMeasureSitesNs β N') ε₁ δ' δ S η h_eq_hyp_66 ζ' (1 / (w.artinGaloisDef_842 Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.artinGaloisDef_842 Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_step_hyp_7268 : ∀ b : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S)),
      NumberField.house ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_hyp_2456 : ∀ b : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S)), T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) ≠ 0)
    (h_sqrt_hyp_54 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.artinGaloisDef_842 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_step_hyp_2050 : (k : ℝ) * (k + 1) / w.artinGaloisDef_842 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) × G =>
        ¬ (T.logSqrtCardDef β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x).CoreArithmeticNs3170 P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) × G,
        if (T.logSqrtCardDef β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x).CoreArithmeticNs3170 P then
          dist ((T.logSqrtCardDef β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x).IsPrimeExistsPred186 P
              (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E))
            (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, AnalyticZeroFree.convexMeasureDef_146 e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.artinGaloisDef_842 Y S with h_lt_hyp_1960
  set derivCoeffNatDegDef := T.logSqrtCardDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 with h_coeff_ne_zero_hyp_14
  set IsFinrankExistsPred132 : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    IsInjMemPred4 (GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G) (GeneralPosition.IsAbsZmodPrimeExistsPred (P : ℕ) (T.IsPrimeCardZmodLePred β P n H' k)) x
    with h_le_hyp_8456
  have h_step_hyp_35436 : ∀ x, IsFinrankExistsPred132 x → (derivCoeffNatDegDef x).CoreArithmeticNs3170 P := fun x hx =>
    (T.artin_galois_prop_of_prime_card_lem_6 β hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 hIn hP hn F.lifts.off x).2
      (by rw [T.artin_galois_eq_of_prime_zmod_lem_62 β hk hx]; exact hx)
  have h_step_hyp_34028 := GeneralPosition.card_le_of_prime_lem_6 (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.val_fld_5632
  have h_le_hyp_12128 : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have polynomial_rings_eq_lem_774 : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right polynomial_rings_eq_lem_1442 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_step_hyp_2050
  have h_eq_hyp_74 : ((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine h_step_hyp_34028.trans (le_of_eq ?_)
    rw [mul_one_div]
  have h_card_le_hyp_224 : ((Finset.univ.filter fun x => ¬ (derivCoeffNatDegDef x).CoreArithmeticNs3170 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_step_hyp_35436 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (derivCoeffNatDegDef x).CoreArithmeticNs3170 P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right h_card_le_hyp_224 h_le_hyp_12128.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_eq_hyp_74
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.prop_fld_2204
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.polynomial_rings_lt_lem_40; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : ConvexMeasureNs1910 n om := AnalyticZeroFree.Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 F.hyps.convex_measure_eq_lem_2594 hi₀
    have hst := AnalyticZeroFree.ConvexMeasureNs2138.convex_measure_prop_lem_68 F.hyps
    set h_eq_hyp_2688 := primeZmodDef_20 (w.sys P h7) n (AnalyticZeroFree.ConvexMeasureNs444.convexMeasureDef_218 t ((k : ℝ) * t) e om) (E 0) ⊞₂
      primeZmodDef_20 (w.sys P h7) n (AnalyticZeroFree.ConvexMeasureNs444.convexMeasureDef_338 e om) (T.primeZmodPrimeDef_2 P n (E 1)) with h_step_hyp_5082
    have h_step_hyp_18502 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, AnalyticZeroFree.convexMeasureDef_146 e om] E =
        (w.core P).convexMeasureDef_4 h_eq_hyp_2688 := by
      rw [T.artin_galois_eq_of_prime_zmod_lem_40 h7 hIn hP hn hst.1 hst.2 hE, h_step_hyp_5082, (w.core P).convex_measure_eq_lem_510]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (IsConvexMeasureExistsPred76 (P : ℕ) (GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G)
          (GeneralPosition.zmodDef_300 (w.sys P h7) n om (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) t e (w.artinGaloisDef_768 Y N') G (T.ConvexMeasureSitesNs β N' ∘ w.IsAbsEventuallyPred10 β))
            y).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ)))) h_eq_hyp_2688 with hd
    have core_arithmetic_exists_lem_630 : ∀ x, (derivCoeffNatDegDef x).CoreArithmeticNs3170 P → dist ((derivCoeffNatDegDef x).IsPrimeExistsPred186 P (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E))
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, AnalyticZeroFree.convexMeasureDef_146 e om] E) =
          d (T.artinGaloisDef_694 β hk x) := by
      intro x hx
      rw [h_coeff_ne_zero_hyp_14, T.artin_galois_prop_of_prime_card_lem_8 β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x hx, h_step_hyp_18502,
        (w.core P).convex_measure_eq_lem_1636.dist_eq]
    have h_ne_zero_hyp_670 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => GeneralPosition.convex_measure_le_lem_244 F y
    have core_arithmetic_exists_lem_828 : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have h_le_hyp_4048 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have h_abs_hyp_36 : ∀ x, (if (derivCoeffNatDegDef x).CoreArithmeticNs3170 P then dist ((derivCoeffNatDegDef x).IsPrimeExistsPred186 P (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E))
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, AnalyticZeroFree.convexMeasureDef_146 e om] E) else 0) ≤
        (if IsFinrankExistsPred132 x then d x else 0) + (if IsFinrankExistsPred132 x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (derivCoeffNatDegDef x).CoreArithmeticNs3170 P <;> by_cases hx : IsFinrankExistsPred132 x
      · rw [if_pos hg, if_pos hx, if_pos hx, core_arithmetic_exists_lem_630 x hg, T.artin_galois_eq_of_prime_zmod_lem_62 β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, core_arithmetic_exists_lem_630 x hg, zero_add]; exact h_ne_zero_hyp_670 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact core_arithmetic_exists_lem_828 x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact h_le_hyp_4048
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => h_abs_hyp_36 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if IsFinrankExistsPred132 x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have h_norm_lt_hyp_26 := GeneralPosition.convex_measure_le_lem_2886 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h_norm_lt_hyp_26
    have hj := sqrt_card_sum_le_lem_12 (fun x => if IsFinrankExistsPred132 x then d x else 0)
      (fun x => by by_cases hx : IsFinrankExistsPred132 x <;> simp only [hx, if_true, if_false] <;> [exact core_arithmetic_exists_lem_828 x; exact le_rfl])
    have hsq : ∀ x, (if IsFinrankExistsPred132 x then d x else 0) ^ 2 = if IsFinrankExistsPred132 x then d x ^ 2 else 0 := fun x => by
      by_cases hx : IsFinrankExistsPred132 x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if IsFinrankExistsPred132 x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_sqrt_hyp_54)
      rw [← e1]
      exact h_norm_lt_hyp_26
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_eq_hyp_74 h_le_hyp_4048
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_step_hyp_2050
    calc _ ≤ ((∑ x, if IsFinrankExistsPred132 x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum h_le_hyp_12128.le
      _ = (∑ x, if IsFinrankExistsPred132 x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1626
