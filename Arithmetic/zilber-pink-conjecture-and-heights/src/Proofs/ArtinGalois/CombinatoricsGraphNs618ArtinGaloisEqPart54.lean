module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042Part2
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs1368

theorem artin_galois_eq_lem_9220 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (ConvexMeasureNs2026.matrixDef_770 x e).map φ = ConvexMeasureNs2026.matrixDef_770 (φ x.1, φ x.2) e := by
  ext i j
  simp [ConvexMeasureNs2026.matrixDef_770, map_mul, map_pow]

theorem artin_galois_prop_of_matrix_lem_20 (q : CoreArithmeticNs226 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.ConvexMeasureNs104 X)
    (t : Matrix κ' κ (𝓞 L)) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map (toF t)) - ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.core_arithmetic_eq_lem_17920 q).tau_2 t X).toReal := by
  have hle := (h.res q).convex_measure_le_of_matrix_lem_34 t X
  have hc := (h.res q).prop_fld_1956 t X
  have hE : h.A.logPrimeSumDef_10 (matrixDef_8 h.ω t) (h.e κ X) ≠ ∞ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem _ (h.finrank_prop_lem_20 _ hX)
  have coeff_ne_zero_of_val_lem : (h.core_arithmetic_eq_lem_17920 q).tau_2 t X ≠ ∞ := by
    have h1 := h.matrix_sum_eq_lem_206 q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (MatrixLinearNs110.log_ne_zero_of_matrix_lem (ℓ := q.1.P) hE) h1
  rw [← (h.res q).convex_measure_eq_lem_6836 (X.map (toF t))]
  have heq : ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ConvexMeasureNs2062.rel, inf_eq_right.2 hle, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  rw [heq]
  exact ENNReal.toReal_mono coeff_ne_zero_of_val_lem hc

theorem card_sum_le_of_matrix_lem_4 {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.ConvexMeasureNs104 X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (CoreArithmeticNs226 L)) :
    ∑ q ∈ s, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t X).toReal * h.galoisLogCardDef q ≤
      h.A.tau_2 (matrixDef_8 h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.logPrimeSumDef_10 (matrixDef_8 h.ω t) (h.e κ X) ≠ ∞ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem _ (h.finrank_prop_lem_20 _ hX)
  have h_step_hyp_26934 : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.core_arithmetic_eq_lem_17920 q).tau_2 t X).toReal ≤
      h.A.matrixMatrixPrimeDef_2 P (matrixDef_8 h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.matrix_sum_eq_lem_206 P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have coeff_ne_zero_of_val_lem : h.A.matrixMatrixPrimeDef P (matrixDef_8 h.ω t) (h.e κ X) ≠ ∞ := MatrixLinearNs110.log_ne_zero_of_matrix_lem (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.core_arithmetic_eq_lem_17920 q).tau_2 t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top coeff_ne_zero_of_val_lem (le_trans (Finset.single_le_sum (f := fun q => (h.core_arithmetic_eq_lem_17920 q).tau_2 t X)
        (fun _ _ => bot_le) hq) h1)
    rw [MatrixLinearNs110.matrix_ne_lem_22, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono coeff_ne_zero_of_val_lem h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have h_abs_hyp_36 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.matrixMatrixPrimeDef_2 ℓ (matrixDef_8 h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [MatrixLinearNs110.matrix_ne_lem_22]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t X).toReal * h.galoisLogCardDef q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.core_arithmetic_eq_lem_17920 q).tau_2 t X).toReal * h.galoisLogCardDef q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.core_arithmetic_eq_lem_17920 q).tau_2 t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.galoisLogCardDef, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.matrixMatrixPrimeDef_2 P (matrixDef_8 h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact h_step_hyp_26934 P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.matrixMatrixPrimeDef_2 P (matrixDef_8 h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.tau_2 (matrixDef_8 h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (MatrixLinearNs110.log_prime_eq_of_matrix_lem hE).sum_le_tsum _ (fun ℓ _ => h_abs_hyp_36 ℓ)

theorem core_arithmetic_le_lem_6378 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have h_le_hyp_12394 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have h_step_hyp_56404 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have diff_on_diff_exists_lem_8 : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [h_step_hyp_56404]; exact Real.log_le_log (by positivity) hsq
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)

theorem log_abs_le_lem_158 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have h_ne_zero_hyp_608 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have core_arithmetic_mem_lem_832 : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg core_arithmetic_mem_lem_832 hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h_ne_zero_hyp_608 hn2) core_arithmetic_mem_lem_832
  have h_le_hyp_3232 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right h_le_hyp_3232 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have mvpoly_poly_eq_lem_1986 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have polynomial_rings_eq_lem_4406 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h_le_hyp_15378 : 0 ≤ n * l := mul_nonneg (by linarith) h_ne_zero_hyp_608
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end ArtinGaloisNs1368

namespace ArtinGaloisNs1368

theorem artin_galois_le_lem_1346 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 → -h.sumDef_304 (E.matrix_linear_le_lem_2438 e e) ≤ logSumDef_24 h c E Hp := by
  obtain ⟨c1, hc1, h_step_hyp_57348⟩ := artin_galois_le_lem_560 h
  obtain ⟨c2, norm_le_lem_26, h_mem_hyp_2074⟩ := artin_galois_le_lem_1150 h
  obtain ⟨matrix_linear_eq_lem_12938, hc3, val_fld_1074⟩ := artin_galois_le_lem_2966 h
  refine ⟨c1 + c2 + 2 * max 1 matrix_linear_eq_lem_12938, by linarith [le_max_left (1 : ℝ) matrix_linear_eq_lem_12938],
    fun {k} E Hp hHp e he1 matrix_linear_eq_lem_6442 => ?_⟩
  have a1 := h_step_hyp_57348 E e he1 matrix_linear_eq_lem_6442
  have a2 := h_mem_hyp_2074 E e he1 matrix_linear_eq_lem_6442
  have a3 := val_fld_1074 E e he1 matrix_linear_eq_lem_6442
  have hR : (0 : ℝ) ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) + 1 := by positivity
  have polynomial_rings_le_lem_1128 : (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * -h.sumDef_304 (E.polynomialRingsDef_1168 e) ≤ (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * IsLogSumLePred2 h matrix_linear_eq_lem_12938 E :=
    mul_le_mul_of_nonneg_left a3 hR
  have polynomial_rings_le_lem_1056 := artin_galois_le_lem_2332 h (c := matrix_linear_eq_lem_12938) E hHp
  have mvpoly_poly_eq_lem_1986 := artin_galois_le_lem_254 h hc1 E hHp
  have polynomial_rings_eq_lem_4406 := artin_galois_le_lem_254 h norm_le_lem_26 E hHp
  rw [← artin_galois_eq_lem_4972, ← artin_galois_eq_lem_4972]
  linarith

end ArtinGaloisNs1368

theorem sum_mem_lem_122 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 → ∀ s : Finset (CoreArithmeticNs226 L),
      ∑ q ∈ s, (ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e))) * h.galoisLogCardDef q ≤
        logSumDef_24 h c E Hp := by
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hreg⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426, hneg⟩ := ArtinGaloisNs1368.artin_galois_le_lem_1346 h
  have core_arithmetic_exists_lem_828 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_step_hyp_40126 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  refine ⟨2 * Real.log artinGaloisDef_1328 + 8 * Real.log (Fintype.card h.D) + 10 + combinatoricsGraphDef_634, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 matrix_linear_eq_lem_6442 s => ?_⟩
  have hw : h.W.ConvexMeasureNs104 (E.matrix_linear_le_lem_2438 e e) := (E.toData2.matrix_linear_prop_lem_1748 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := ConvexMeasureNs2026.matrixDef_770 p e
  have htF : (toF t : Matrix Unit (Fin e) L) = ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, ConvexMeasureNs2026.matrixDef_770]
  have hcol : ∑ q ∈ s, (ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e))) * h.galoisLogCardDef q ≤
      h.A.tau_2 (matrixDef_8 h.ω t) (h.e (Fin e) (E.matrix_linear_le_lem_2438 e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (ArtinGaloisNs1368.card_sum_le_of_matrix_lem_4 h (E.matrix_linear_le_lem_2438 e e) hw t s)
    have hwt : 0 ≤ h.galoisLogCardDef q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have h_card_le_hyp_328 : t.map q.1.ι = ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e := ArtinGaloisNs1368.artin_galois_eq_lem_9220 _ p e
    have hq := ArtinGaloisNs1368.artin_galois_prop_of_matrix_lem_20 h q (E.matrix_linear_le_lem_2438 e e) hw t
    rw [htF, h_card_le_hyp_328] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have h_le_hyp_9732 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have h_step_hyp_7268 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, ConvexMeasureNs2026.matrixDef_770]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have h_step_hyp_58122 := hreg t _ h_step_hyp_7268
  have h_le_hyp_1950 : 0 < artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have core_arithmetic_eq_lem_15176 := h.toExt.log_card_le_of_matrix_lem (E.matrix_linear_le_lem_2438 e e) hw t h_le_hyp_1950 h_step_hyp_58122
  rw [htF] at core_arithmetic_eq_lem_15176
  have hk : h.W.ConvexMeasureNs104 (E.matrix_linear_le_lem_2438 e e ⊓ (⊥ : h.W.M.Sub Unit).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf hw (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot _))
  have hK := h.toExt.artin_galois_le_lem_2254 _ hk
  have hI := h.toExt.artin_galois_le_lem_2254 _ (CoreArithmeticNs170.ConvexMeasureNs104.map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
      _ = 1 := by rw [ConvexMeasureNs826.card_eq_lem_38, h.W.mass]; simp
  have h_log_le_hyp_632 : Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) = Real.log artinGaloisDef_1328 + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have h_log_le_hyp_270 : 0 ≤ Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) := by
    rw [h_log_le_hyp_632]; have := Real.log_nonneg h_le_hyp_9732; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at core_arithmetic_eq_lem_15176
  push_cast at core_arithmetic_eq_lem_15176
  have h_step_hyp_14068 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_le_hyp_1782 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have matrix_linear_eq_lem_4016 : (e : ℝ) ≤ 2 * E.PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
  have h_le_hyp_1666 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, h_le_hyp_696⟩ := ArtinGaloisNs1368.core_arithmetic_le_lem_6378 matrix_linear_eq_lem_4016 h_le_hyp_1666 h_step_hyp_14068 h_le_hyp_1782
  have ideal_iff_lem_88 : coreArithmeticDef_2634 (e + 1) ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1))) := by
    unfold coreArithmeticDef_2634; push_cast; exact h_le_hyp_696
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have h_log_le_hyp_358 : 0 ≤ Real.log Hp := Real.log_nonneg h_le_hyp_9732
  have h_mem_hyp_3654 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem h_log_le_hyp_358
  have h_step_hyp_6798 : ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) *
      Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg h_log_le_hyp_270
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) core_arithmetic_exists_lem_828
  have h_eq_hyp_8302 : Real.log artinGaloisDef_1328 + 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)))) +
      4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      logSumDef_24 h (2 * Real.log artinGaloisDef_1328 + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [artin_galois_eq_lem_10340]
    unfold abelianHeightsDef_2
    exact ArtinGaloisNs1368.log_abs_le_lem_158 (by linarith) hℓ (log_sum_le_lem_48 h E) h_step_hyp_40126 core_arithmetic_exists_lem_828 h_log_le_hyp_358
  have hX := hneg E Hp hHp e he1 matrix_linear_eq_lem_6442
  rw [← artin_galois_eq_lem_4972]
  linarith [h_log_le_hyp_632]

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634
