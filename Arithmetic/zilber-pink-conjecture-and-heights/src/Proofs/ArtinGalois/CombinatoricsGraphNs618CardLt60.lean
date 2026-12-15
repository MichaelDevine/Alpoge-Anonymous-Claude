module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs174

private theorem card_lt_lem_60 (w : CombinatoricsGraphNs232 L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem artin_galois_lt_of_card_sum_lem_2 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) (f : CoreArithmeticNs226 L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (CoreArithmeticNs226 L), ∑ q ∈ T, f q * w.galoisLogCardDef q ≤ B) :
    ω.ConvexMeasureNs2124 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, f (w.convexMeasureDef_482 P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.IsMultiplicativeSpectrumPoint then f (w.convexMeasureDef_482 P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_lt_lem_60 w
  have hT := hB (ω.S.attach.image fun P => w.convexMeasureDef_482 P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : CoreArithmeticNs226 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.convexMeasureDef_482 P.1 (hω P.2)) * w.galoisLogCardDef (w.convexMeasureDef_482 P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), AnalyticZeroFree.Field.Ext.galoisLogCardDef, CombinatoricsGraphNs232.convexMeasureDef_482]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem log_abs_le_lem_168 (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem artin_galois_le_of_abs_lem_2 {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end ArtinGaloisNs174

open ArtinGaloisNs174 in
theorem artin_galois_prop_of_card_lem_62 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {k : ℕ} (E : w.ArtinGaloisNs1830 k) (Q : ℕ) {M : ℝ}
    (hM : w.logSumDef w.artinGaloisDef_1328 E (Q + k) ≤ M) :
    ω.ConvexMeasureNs2124 (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 (w.convexMeasureDef_482 P hP) E' →
        dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 ((-((v : ℕ) : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 := by
  classical
  have h_eq_hyp_1778 : (0 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1)) with h_step_hyp_26958
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by rw [h_step_hyp_26958]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have h_le_hyp_9732 : 1 ≤ Hp := le_max_right _ _
  have hMb : w.logSumDef w.artinGaloisDef_1328 E Hp ≤ M := by
    have he : w.logSumDef w.artinGaloisDef_1328 E Hp = w.logSumDef w.artinGaloisDef_1328 E (Q + k) := by
      simp only [hHp, ConvexMeasureReductionNs.logSumDef, log_abs_le_lem_168]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have matrix_linear_exists_lem_288 : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have core_arithmetic_eq_lem_15176 := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast h_le_hyp_9732
  have key : ∀ o : Option (Fin k), ω.ConvexMeasureNs2124 ((Fintype.card w.D : ℝ) * (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 (w.convexMeasureDef_482 P hP) E' →
        dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((pt o : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, h_step_hyp_51018, h_step_hyp_45708, hdist⟩ := w.val_fld_6436.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      h_le_hyp_9732 (artin_galois_le_of_abs_lem_2 (matrix_linear_exists_lem_288 o)) (artin_galois_le_of_abs_lem_2 h1)
    have hm := artin_galois_lt_of_card_sum_lem_2 w hω err h_step_hyp_51018 h_ideal_norm_ideal_lt_hyp_12 fun T => (h_step_hyp_45708 T).trans hMb
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm (le_of_eq ?_) ?_
    · rw [h_step_hyp_26958]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.val_fld_550
      have h4 : (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' h_exp_le_hyp_114
      have coeff_ne_zero_of_val_lem : ((w.convexMeasureDef_482 P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.convexMeasureDef_482 P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.convexMeasureDef_482 P hSp) E' h_exp_le_hyp_114 coeff_ne_zero_of_val_lem
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have norm_le_lem_26 : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.convexMeasureDef_482 P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : PrimeZmodPrimeStruct P) := map_intCast _ _
      have norm_le_lem_352 : (w.convexMeasureDef_482 P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : PrimeZmodPrimeStruct P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, norm_le_lem_26, hi1, norm_le_lem_352] at h2
      have h_step_hyp_26672 : w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.primeDef_126 (w.convexMeasureDef_482 P hSp) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [CombinatoricsGraphNs232.zmodZmodDef, dif_pos hSp]
        rfl
      rw [h_step_hyp_26672]
      have hlt : 4 * (E.PolynomialRingsNs1248 : ℝ) * err (w.convexMeasureDef_482 P hSp) < 1 := by
        have hP' := hP hSp
        have h_eq_hyp_8490 : 4 * (E.PolynomialRingsNs1248 : ℝ) * err (w.convexMeasureDef_482 P hSp) ≤ 4 * (E.PolynomialRingsNs1248 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.PolynomialRingsNs1248 : ℝ) * K < 1 := by
          rw [h_step_hyp_26958]
          have hpos : (0 : ℝ) < 4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.primeDef_126 (w.convexMeasureDef_482 P hSp) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((pt o : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω core_arithmetic_eq_lem_7230 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' h_exp_le_hyp_114
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' h_exp_le_hyp_114
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' h_exp_le_hyp_114

end AnalyticZeroFree.Field.Quantitative
