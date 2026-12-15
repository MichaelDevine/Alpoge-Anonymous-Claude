import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical

namespace ArtinGaloisNs1784

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem val_le_lem_50 {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : MatrixLinearNs622 b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [val_le_lem_4 V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem val_ne_zero_lem_74 [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : MatrixLinearNs622 b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [convex_measure_eq_lem_120, MatrixLinearNs1896.val_eq_lem_270 hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := val_le_lem_50 (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, matrix_linear_exists_lem_1318, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := val_le_lem_50          (K := K) hb matrix_linear_exists_lem_1318 (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem artin_galois_le_lem_24 {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -matrixLinearDef_900 C + q * matrixLinearDef_900 T + matrixLinearDef_900 A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have val_fld_2864 : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [matrixLinearDef_900] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem artin_galois_eq_lem_1000 (abs_exists_lem_148 : MatrixLinearStruct228) (hL : CoreArithmeticValuesNs L t) [IsAlgClosed K] : EffectiveForm L Ω (convex_measure_eq_lem_120 K t) := by
  refine MatrixLinearNs1896.val_ne_zero_lem_58.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((abs_exists_lem_148.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, h_le_hyp_8702, hτ, hf⟩ := val_ne_zero_lem_74 (t := t) hb
  have h1 := val_le_lem_50 (K := K) hb h_le_hyp_8702 (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem artin_galois_prop_lem_2146 (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) (hL : CoreArithmeticValuesNs L t) [IsAlgClosed K] (N : ArtinGaloisNs28 K) (c : ArtinGaloisDefsNs6 L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : ConvexMeasureNs18 fun b => -matrixLinearDef_900 (b.1 (c b)))
    (hN : ∀ b V, MatrixLinearNs622 b.1 V → ∀ u, GeneralPosition N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b))) : EffectiveForm L Ω (N - q • convex_measure_eq_lem_120 K t) := by
  obtain ⟨hT, hTm, -⟩ := abs_exists_lem_148.val_fld_4148 L Ω t hL
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hL
  have h_step_hyp_6192 : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => (q : ℝ) * matrixLinearDef_900 (max 1 (b.1 t)) :=
    ConvexMeasureNs18.map₂ mvpolyPolySumDef_62.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b)) + (q : ℝ) * matrixLinearDef_900 (max 1 (b.1 t)) :=
    ConvexMeasureNs18.map₂ mvpolyPolySumDef_62.both (· + ·) (by simp) hs h_step_hyp_6192
  have hm : integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b)) + (q : ℝ) * matrixLinearDef_900 (max 1 (b.1 t))) =
      (integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b))) - q := by
    have h1 : integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b)) + (q : ℝ) * matrixLinearDef_900 (max 1 (b.1 t))) =
        (integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b))) + integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => (q : ℝ) * matrixLinearDef_900 (max 1 (b.1 t)) :=
      mvpolyPolySumDef_62.val_fld_2324.add _ _ hs h_step_hyp_6192
    have h2 : (integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => (q : ℝ) * matrixLinearDef_900 (max 1 (b.1 t))) =
        (q : ℝ) * integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t)) :=
      mvpolyPolySumDef_62.val_fld_2324.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := abs_exists_lem_148.SchemesCurvesStruct118 L Ω t hL _ hψ (by rw [hm]; linarith)
  refine MatrixLinearNs1896.val_ne_zero_lem_58.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((abs_exists_lem_148.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • convex_measure_eq_lem_120 K t) + (q.num.toNat : ℚ) • convex_measure_eq_lem_120 K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • convex_measure_eq_lem_120 K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have log_height_finrank_log_le_lem_8 := congrArg (fun D => MatrixLinearNs1896.matrix_linear_le_lem_4 D V) hD
  simp only [MatrixLinearNs1896.core_arithmetic_le_lem_6606, MatrixLinearNs1896.abs_sum_prod_mem_lem_12] at log_height_finrank_log_le_lem_8
  obtain ⟨τ, h_le_hyp_8702, hτ, hf⟩ := val_ne_zero_lem_74 (t := t) hb
  obtain ⟨u, hu0, hu⟩ := MatrixLinearNs1896.val_ne_zero_lem_98 N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ MatrixLinearNs1896.matrix_linear_le_lem_4 N V := by
    rw [← hu, val_le_lem_4 V hu0]
    exact hN b V hb u (MatrixLinearNs1896.prime_iff_lem_2.2 hu)
  have h_eq_hyp_6764 : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    artin_galois_le_lem_24 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have core_arithmetic_eq_lem_15176 := val_le_lem_50 (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, h_le_hyp_8702]) (by simpa only [map_mul, map_pow, hτ] using h_eq_hyp_6764)
  simp only [map_mul, map_pow, ← hf] at core_arithmetic_eq_lem_15176
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V ^ q.num.toNat ≤
      MatrixLinearNs1896.matrix_linear_le_lem_4 (N - q • convex_measure_eq_lem_120 K t) V ^ q.den * MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V ^ q.num.toNat := by
    rw [log_height_finrank_log_le_lem_8]
    exact core_arithmetic_eq_lem_15176.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← MatrixLinearNs1896.artin_galois_iff_lem q.den_nz]
  have hX := pow_ne_zero q.num.toNat (MatrixLinearNs1896.artin_galois_ne_zero_lem_692 (convex_measure_eq_lem_120 K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V ^ q.num.toNat)⁻¹

end ArtinGaloisNs1784

theorem artin_galois_eq_lem_10444 : IsMatrixLinearEqPred1592 := by
  intro k abs_exists_lem_148 _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (convex_measure_eq_lem_120 K t) := hH _ (ArtinGaloisNs1784.artin_galois_eq_lem_1000 abs_exists_lem_148 hL)
  have key : ∀ q : ℚ, (q : ℝ) < (integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b))) → (q : ℝ) * B H (convex_measure_eq_lem_120 K t) ≤ B H N := by
    intro q hq
    have := hH _ (ArtinGaloisNs1784.artin_galois_prop_lem_2146 k abs_exists_lem_148 hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end Arithmetic2.Parshin.ArtinGaloisNs2
