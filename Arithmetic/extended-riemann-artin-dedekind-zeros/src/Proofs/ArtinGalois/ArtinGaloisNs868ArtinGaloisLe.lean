module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe452
public import Proofs.ArtinGalois.ArtinGaloisNs3064SumLe1180
public import Proofs.ArtinGalois.ArtinGaloisNs980ArtinGaloisLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs868
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_prime_lem_52 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : ConvexMeasureNs884 L}
    (ha : ArtinGaloisNs2378 w sc c B m a) (hQ : ConvexMeasureNs1540 w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW
  have hT := sc.artin_galois_le_lem_1846
  have hτ := sc.core_arithmetic_lt_lem_244
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have h_lt_hyp_2036 : 0 < g.β := by linarith
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_le_hyp_5008 (by omega)).trans h_le_hyp_10894
  have h_le_hyp_32 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left h_mem_hyp_2884 h_lt_hyp_2036.le
    rwa [mul_inv_cancel₀ h_lt_hyp_2036.ne'] at this
  obtain ⟨-, h_step_hyp_49020⟩ := sc.computable_exists_lem_38 P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h_step_hyp_1450 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le h_step_hyp_49020 m
  have h_mem_hyp_2608 : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le h_step_hyp_1450
  have h_le_hyp_11268 : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have h_le_hyp_15048 : 0 < sc.lo := by linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos h_mem_hyp_2608 h_le_hyp_15048) h_le_hyp_11268
  rw [div_le_div_iff₀ h_ne_zero_hyp_604 (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right h_step_hyp_1450 (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) h_le_hyp_32) h_mem_hyp_2608.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo h_mem_hyp_2608.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left h_le_hyp_11268 hτ.le

theorem log_sqrt_le_of_prime_zmod_lem (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (polynomial_rings_lt_lem_106 : ∀ j μ, a j μ ≤ 1) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (w.combinatoricsGraphDef_32.cone_2 P n a E)), ← convex_measure_eq_zero_lem_266, w.convex_measure_eq_of_prime_zmod_lem_30 P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := log_le_lem_1396 (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast polynomial_rings_lt_lem_106 j μ)
    simpa using h
  · have h0 : w.combinatoricsGraphDef_32.cone_2 P n a E = 0 := by
      unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem convex_measure_le_lem_1508 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i)) (polynomial_rings_lt_lem_106 : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (PolynomialRingsNs2332.ArtinGaloisNs3064.sum_le_lem_1362 _ _).trans ?_
  calc ∑ i ∈ Finset.univ, norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => log_sqrt_le_of_prime_zmod_lem w P (ha i) (polynomial_rings_lt_lem_106 i) (convex_measure_prop_of_zmod_lem_218 hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem sqrt_le_of_log_card_lem_2 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) {Γ : Type} [Fintype Γ] {Z Z' : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : card_abs_prod_le_lem (fun o => Z o ≠ Z' o) ≤ δ) (h_step_hyp_46556 : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (IsMvpolyPolyIdealEqZeroPred12 w.W Z) (IsMvpolyPolyIdealEqZeroPred12 w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have hτ := sc.prop_fld_2020
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_sum_hyp_338 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 val_fld_2864
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt val_fld_2864.le
  have prop_fld_1244 : 0 ≤ δ := (ConvexMeasureNs72.convex_measure_le_lem_3616 _).trans hδ
  have h_lt_hyp_1600 : sc.e ≤ 1 := he1.trans (by rw [div_le_one val_fld_2864]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le h_lt_hyp_1600
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := h_step_hyp_46556
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ val_fld_2864.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have h_lt_hyp_562 : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have h_le_hyp_14658 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [h_lt_hyp_562]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_hyp_14658)
  have h_step_hyp_16180 : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee val_fld_2864.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le h_lt_hyp_1600
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := convex_measure_le_of_log_card_lem_4 w.W IsConvexMeasureExistsPred82 hZ' hδ h12 hΓ
  have matrix_eq_lem_2288 := ArtinGaloisNs980.artin_galois_le_lem_1834 prop_fld_1244 (by positivity) h12 hx h_step_hyp_16180
  calc dist (IsMvpolyPolyIdealEqZeroPred12 w.W Z) (IsMvpolyPolyIdealEqZeroPred12 w.W Z') ≤ 2 * coreArithmeticDef_620 δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem artin_galois_eq_of_prime_zmod_lem_44 (w : CombinatoricsGraphNs232 L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V : ν → towerBound → convexMeasureDef_696 w.D q₁} {V' : ν → towerBound → convexMeasureDef_696 w.D q₂}
    (h : w.IsPrimeZmodPropPred2 P n ε E fun k => w.artinGaloisDef_1058 1 (V' k))
    (hδ : card_abs_prod_le_lem (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.IsPrimeZmodPropPred2 P n (ε + δ) E fun k => w.artinGaloisDef_1058 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have core_arithmetic_eq_lem_15176 : w.artinGaloisDef_1058 1 (V α) o = w.artinGaloisDef_1058 1 (V' α) o := by
    show AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (V α o) = AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (V' α o)
    simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, hC α]
  show ¬(E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (V α) o))
  rw [core_arithmetic_eq_lem_15176, hB]
  exact fun h' => h' rfl

theorem witt_subspace_le_lem_14 {T k d c : ℝ} (hT : 100 ≤ T) (schemes_curves_mem_lem_272 : 1 ≤ k) (h_le_hyp_14932 : k ^ 4 ≤ T) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ c)
    (prop_fld_2202 : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have val_fld_2864 : 0 < T := by linarith
  have hc1 : 1 ≤ c := core_arithmetic_eq_lem_3242.trans hdc
  have h_eq_hyp_1426 : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans prop_fld_2202
  have h_eq_hyp_7690 : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans h_eq_hyp_1426
  have val_fld_6406 : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) val_fld_2864.le (by norm_num)).1 h4

theorem artin_galois_le_lem_1042 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using convex_measure_eq_lem_7224 a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := convex_measure_eq_lem_7224 b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem abs_le_lem_1808 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (a y y' : X) (h : tensorLiouvilleDef_126 a y' = 0) :
    |tensorLiouvilleDef_126 a y| ≤ norm_integral_eq_of_measurable_lem a * dist y y' := by
  have := abs_le_lem_896 a y y'
  rwa [h, sub_zero] at this

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs868
