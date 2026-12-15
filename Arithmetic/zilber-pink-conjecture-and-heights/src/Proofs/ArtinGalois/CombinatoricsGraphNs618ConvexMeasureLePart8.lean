module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.convex_measure_le_of_prime_zmod_lem_4 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    0 ≤ tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := by
  exact w.combinatoricsGraphDef_32.convex_measure_le_of_prime_zmod_lem_4 P ha hE IsConvexMeasureExistsPred82

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.zmod_prop_of_prime_lem_38 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.prime_exists_lem_16 (J.artin_galois_le_lem_506 hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have prod_prop_lem := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  rw [div_le_iff₀ hq]
  have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
  push_cast at h_mem_hyp_3346 ⊢
  nlinarith

theorem CombinatoricsGraphNs232.convex_measure_le_lem_442 {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) (h : ω.ConvexMeasureNs2124 ε fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.artinGaloisDef_1328 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ tensorLiouvilleDef_126 x x' := by
  have hd := w.sqrt_le_of_card_lem hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_36 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    sc.ω.ConvexMeasureNs2124 sc.e fun P => dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤
      sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 hP
  obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_38 w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.zmodZmodDef P (J.Y X)) c ≤ sc.e ∧ 0 ≤ tensorLiouvilleDef_126 c (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) :=
    ⟨w.combinatoricsGraphDef_32.cone_2 P sc.n a E, hQ E hE, w.convex_measure_le_of_prime_zmod_lem_4 P J.convex_measure_eq_lem_2594 hE.deriv_norm_eventually_lem IsConvexMeasureExistsPred82⟩
  rw [w.artin_galois_eq_lem_9932 hSp IsConvexMeasureExistsPred82]
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
  have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := (w.artin_galois_eq_lem_10470 hSp (J.Y X)).2
  have hnc : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have h_eq_hyp_6180 := dist_triangle c (w.zmodZmodDef P (J.Y X)) 0
    have h_eq_hyp_8490 : dist c (w.zmodZmodDef P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_integral_eq_of_measurable_lem c = dist c 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (J.Y X)) = dist (w.zmodZmodDef P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16]
    have h0 := convex_measure_eq_zero_lem_728 c
    nlinarith
  calc dist (w.zmodZmodDef P (J.Y X)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
      ≤ dist (w.zmodZmodDef P (J.Y X)) c + dist c (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end AnalyticZeroFree.Field.Quantitative
