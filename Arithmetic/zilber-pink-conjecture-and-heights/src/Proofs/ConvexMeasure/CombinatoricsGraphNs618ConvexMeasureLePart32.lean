module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.convex_measure_le_of_prime_zmod_lem_4 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    0 ≤ tensorLiouvilleDef_126 (w.cone_2 P n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h
  · rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
    exact AnalyticZeroFree.Cone.core_arithmetic_lt_lem_72 (w.sys P h) ha hE ((convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82)
  · simp

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.zmod_prop_of_prime_lem_38 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have prod_prop_lem := J.hat
  have hτ := sc.core_arithmetic_lt_lem_244
  rw [div_le_iff₀ hq]
  have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
  push_cast at h_mem_hyp_3346 ⊢
  nlinarith

theorem CombinatoricsGraphNs232.convex_measure_le_lem_442 {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : ConvexMeasureNs10) (h : ω.ConvexMeasureNs2124 ε fun P => dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ tensorLiouvilleDef_126 x x' := by
  have hd := w.sqrt_le_of_card_lem hx hx' hδ hS hS' hK ω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_36 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    sc.ω.ConvexMeasureNs2124 sc.e fun P => dist (w.A.primeDef_126 P (J.Y X)) (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ≤
      sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hN le_rfl ?_
  intro P hP hQ
  obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_38 w hX hP
  have h1 := hQ E hE
  rw [convex_measure_eq_lem_3152 P IsConvexMeasureExistsPred82]
  have hpos := w.convex_measure_le_of_prime_zmod_lem_4 P J.convex_measure_eq_lem_2594 hE.deriv_norm_eventually_lem IsConvexMeasureExistsPred82
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
  have hr : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := MatrixLinearNs110.convex_measure_eq_lem_3584 P _
  have hnc : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have h_eq_hyp_6180 := dist_triangle (w.cone_2 P sc.n a E) (w.A.primeDef_126 P (J.Y X)) 0
    have h_eq_hyp_8490 : dist (w.cone_2 P sc.n a E) (w.A.primeDef_126 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) = dist (w.cone_2 P sc.n a E) 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (J.Y X)) = dist (w.A.primeDef_126 P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist (w.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16]
    have h0 := convex_measure_eq_zero_lem_728 (w.cone_2 P sc.n a E)
    nlinarith
  calc dist (w.A.primeDef_126 P (J.Y X)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
      ≤ dist (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n a E) + dist (w.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end AnalyticZeroFree
