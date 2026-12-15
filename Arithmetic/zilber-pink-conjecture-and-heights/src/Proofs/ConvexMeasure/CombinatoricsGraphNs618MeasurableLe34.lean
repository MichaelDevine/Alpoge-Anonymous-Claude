module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ConvexMeasure.CoreArithmeticNs3406ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

private theorem measurable_le_lem_34 (k : ℕ) (lam : ℝ) : Measurable (AnalyticZeroFree.convexMeasureDef_92 k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

private theorem convex_measure_le_lem_3126 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (val_fld_4140 : 0 < lam) (μ : ℝ) :
    AnalyticZeroFree.convexMeasureDef_92 k lam μ ≤ 1 := by
  unfold AnalyticZeroFree.convexMeasureDef_92
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) val_fld_4140.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right val_fld_4140]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

private theorem convex_measure_le_lem_1496 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (val_fld_4140 : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((CoreArithmeticNs3406.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)]
  exact CoreArithmeticNs3406.convex_measure_le_lem_4164 (convex_measure_le_lem_3126 hk val_fld_4140 μ) he N m

private theorem convex_measure_prop_lem_1600 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (val_fld_4140 : 0 < lam) {D n : ℕ}
    (hD : 1 ≤ D) (h_exists_hyp_264 : D ≤ n) (N : ℕ) : ConvexMeasureNs1910 n (AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (CoreArithmeticNs3406.measurable_eq_lem_224 (measurable_le_lem_34 k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (CoreArithmeticNs3406.convex_measure_le_lem_4164 (convex_measure_le_lem_3126 hk val_fld_4140 μ) he N m)
  · exact Real.toNNReal_le_toNNReal (CoreArithmeticNs3406.convex_measure_le_lem_1464 he N (Nat.le_succ m))
  · funext μ
    show (CoreArithmeticNs3406.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [CoreArithmeticNs3406.core_arithmetic_eq_zero_lem_116 (convex_measure_le_lem_3126 hk val_fld_4140 μ) hD N (h_exists_hyp_264.trans hm), Real.toNNReal_zero]

private theorem convex_measure_eq_lem_5484 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem convex_measure_prop_lem_302 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) :
    ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_step_hyp_24496, h_eventually_hyp_194⟩ := ha
  obtain ⟨artin_galois_exists_lem_376, ⟨B, hB⟩, h_step_hyp_60308, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (artin_galois_exists_lem_376 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_step_hyp_24496 m μ) (h_step_hyp_60308 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_eventually_hyp_194 m hm, hbz m hm, add_zero]

private theorem convex_measure_prop_lem_1654 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, h_step_hyp_24496, h_eventually_hyp_194⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (h_step_hyp_24496 m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, h_eventually_hyp_194 m hm, _root_.smul_zero]

private theorem sum_mem_lem_738 {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ B ∈ s, ConvexMeasureNs1910 n (a B)) : ConvexMeasureNs1910 n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact convex_measure_eq_lem_5484 n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact convex_measure_prop_lem_302 (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

private theorem prime_eq_of_log_lem {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : ConvexMeasureNs1910 n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

private theorem log_le_of_galois_lem_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L}
    {ω : ConvexMeasureNs10} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have h_eq_hyp_1520 : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  have h_step_hyp_14350 : (Fintype.card w.D : ℝ) * Real.log (q : ℝ) ≤ S := (hq ()).1
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := (one_le_pow₀ hP1).trans h1
  have h_log_le_hyp_998 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
  have coeff_ne_zero_of_val_lem : Nonempty w.D := Module.Basis.index_nonempty w.ω
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.mpr coeff_ne_zero_of_val_lem
  have hlq : Real.log (q : ℝ) ≤ S := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem log_sqrt_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : IsLogSqrtExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ → 2 ≤ CoreArithmeticNs428 → Real.log S ≤ CoreArithmeticNs428 → Real.log G ≤ CoreArithmeticNs428 →
    Real.log Y ≤ CoreArithmeticNs428 → (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * CoreArithmeticNs428 ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * CoreArithmeticNs428 ^ c) ≤ G →
    w.ConvexMeasureNs74 ω S n
      (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * CoreArithmeticNs428 ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G CoreArithmeticNs428 z Y n k q _ s lam D N wt hreg prop_fld_2202 h_step_hyp_14172 hL h_finrank_le_hyp_28 h_eq_hyp_4060 h_step_hyp_25244 hn hk hq hz h_step_hyp_57614 h_step_hyp_3496 hs hB h_step_hyp_25618
    h_sum_eq_hyp_24
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast schemes_curves_mem_lem_272
  have val_fld_4140 : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right core_arithmetic_exists_lem_758).mp (lt_of_lt_of_le (pow_pos (mul_pos core_arithmetic_exists_lem_758 hS0) c) (hB B hBs).2.2.2.1)
  have hnl := log_le_of_galois_lem_2 hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have h_mem_hyp_1082 : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, ConvexMeasureNs1910 n (AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) :=
    fun B hBs => convex_measure_prop_lem_1600 schemes_curves_mem_lem_272 (val_fld_4140 B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have h_mem_hyp_1596 : ∀ B ∈ s, ∀ m μ,
      (AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B := fun B hBs m μ => by
    have h := convex_measure_le_lem_1496 schemes_curves_mem_lem_272 (val_fld_4140 B hBs) (D B) (N B) m μ
    have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
    linarith
  have h_le_hyp_9900 : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans h_step_hyp_25618
  have h_mem_hyp_2480 : ∀ B ∈ s, ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine prime_eq_of_log_lem (convex_measure_prop_lem_1654 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (h_mem_hyp_1596 B hBs m μ) (NNReal.coe_nonneg _)).trans (h_le_hyp_9900 B hBs)
  have h_abs_hyp_36 : ∀ B ∈ s, w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (wt B * (N B * lam B * z * CoreArithmeticNs428 ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, h_exists_hyp_264, hN, artin_galois_exists_lem_838, h_eq_hyp_1020, h_eq_hyp_7112, h_step_hyp_60128, hwe, h_dvd_hyp_186⟩ := hB B hBs
    have h1 := hc w ω β S G CoreArithmeticNs428 z (lam B) Y n (D B) (N B) k q hreg prop_fld_2202 h_step_hyp_14172 hL h_finrank_le_hyp_28 h_eq_hyp_4060 h_step_hyp_25244 hD h_exists_hyp_264 hn hN hk
      artin_galois_exists_lem_838 h_eq_hyp_1020 h_eq_hyp_7112 hq hz h_step_hyp_57614 h_step_hyp_3496
    have ha : ConvexMeasureShapesNs ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) :=
      prime_eq_of_log_lem (hst B hBs) (fun m μ => by linarith [h_mem_hyp_1596 B hBs m μ, h_mem_hyp_1082 B hBs]) hS1 hnl
    have hca : ConvexMeasureShapesNs ω S n (wt B • fun (_ : Nat.Primes) (_ : Unit) =>
        AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) :=
      h_mem_hyp_2480 B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact h_mem_hyp_1082 B hBs
    exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.smul hreg ha h_step_hyp_60128 hca hq h_dvd_hyp_186 he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have h_step_hyp_50618 : ConvexMeasureShapesNs ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine prime_eq_of_log_lem
      (sum_mem_lem_738 s fun B hBs => convex_measure_prop_lem_1654 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) h_step_hyp_25618
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h_mem_hyp_1596 B hBs m μ) (NNReal.coe_nonneg _)
  have h_le_hyp_7698 : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * CoreArithmeticNs428 ^ c) ≤ G := fun B hBs => by
    have h_step_hyp_21172 : 0 ≤ z := by linarith
    have h_le_hyp_4022 : 0 ≤ CoreArithmeticNs428 ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * CoreArithmeticNs428 ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (val_fld_4140 i hi).le) h_step_hyp_21172) h_le_hyp_4022)) hBs).trans h_sum_eq_hyp_24
  have hsum := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_8 hreg s hs (β := β)
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * CoreArithmeticNs428 ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    h_mem_hyp_2480 h_step_hyp_50618 hq h_le_hyp_7698 h_sum_eq_hyp_24 (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) h_abs_hyp_36
  rw [← heq]
  exact hsum

end AnalyticZeroFree.Field.Quantitative
