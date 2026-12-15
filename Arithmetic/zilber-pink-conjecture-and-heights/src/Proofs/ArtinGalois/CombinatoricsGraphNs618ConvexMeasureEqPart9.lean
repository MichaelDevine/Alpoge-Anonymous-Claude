module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_30 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P n a E) (w.combinatoricsGraphDef_32.cone_2 P n b E) = Cone.matrixMatrixDef_4 P n a b :=
  w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_30 P h7 ha hb hE

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.zmod_prop_of_prime_lem_20 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)
    {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n (sc.τ / 10) E (w.artinGaloisDef_1058 β X) := by
  have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 hP
  obtain ⟨E, hE⟩ := prime_exists_lem_16 w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have deriv_coeff_nat_deg_le_lem_6 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hb := J.hat
  have h_step_hyp_55956 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans deriv_coeff_nat_deg_le_lem_6)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1418.convex_measure_prop_of_zmod_lem_18 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : towerBound → ZMod ((P : ℕ) ^ n)} {V V' : towerBound → 𝓞 L}
    (h : w.ConvexMeasureNs1418 P n τ E V) (h' : card_abs_prod_le_lem (fun o => V o ≠ V' o) ≤ τ') : w.ConvexMeasureNs1418 P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.matrix_linear_exists_lem_470 P n (V' o)} ⊆ {o | E o ≠ w.matrix_linear_exists_lem_470 P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (V' o)) ≤
      card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (V o)) + card_abs_prod_le_lem (fun o => V o ≠ V' o) := by
    unfold card_abs_prod_le_lem
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem CoreArithmeticNs3364.convex_measure_le_lem_3922 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.artinGaloisDef_1328 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.polynomial_rings_lt_lem_40
  have hG : 100 ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have h_le_hyp_6862 := sc.ω.val_fld_550
  have he1 := sc.zmod_ne_lem_36
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ sc.G := hc.trans sc.polynomial_rings_le_lem_1844
  have h_le_hyp_6002 : (Fintype.card w.D : ℝ) ≤ sc.G := w.finrank_card_le_lem_22.trans polyCoeffSumDef_2
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.finrank_card_le_lem_22]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_mem_hyp_3442 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have h_le_hyp_2050 : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have val_fld_4718 : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ h_ne_zero_hyp_1506.le h_mem_hyp_3442 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have h_eq_hyp_322 : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.prop_fld_1558
  rw [div_le_iff₀ (by positivity)]
  have h_step_hyp_41014 : sc.G + sc.G + w.artinGaloisDef_1328 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.artinGaloisDef_1328 * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have core_arithmetic_prop_lem_2620 : 2 * sc.G * sc.e + 18 * w.artinGaloisDef_1328 * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right polyCoeffSumDef_2 (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.artinGaloisDef_1328 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [h_step_hyp_41014, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.artinGaloisDef_1328 * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.artinGaloisDef_1328 * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul h_le_hyp_6002 core_arithmetic_prop_lem_2620 hpos h_ne_zero_hyp_1506.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have h_step_hyp_50644 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [h_step_hyp_50644, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem CombinatoricsGraphNs232.convex_measure_le_lem_3322 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364)
    {x x' : w.W.M.F} (hx : w.ConvexMeasureNs14 x sc.G sc.G sc.e) (hx' : w.ConvexMeasureNs14 x' sc.G sc.G sc.e) (hω : w.ArtinGaloisNs846 sc.ω)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.ConvexMeasureNs2124 ε fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.zmod_ne_lem_36
  have hG : 100 ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.sqrt_le_of_card_lem hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [CoreArithmeticNs3364.convex_measure_le_lem_3922 w sc hc])
  have h_dvd_hyp_98 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98] at key
  linarith

end AnalyticZeroFree.Field.Quantitative
