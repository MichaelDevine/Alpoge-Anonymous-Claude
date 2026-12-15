module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232)

theorem prime_zmod_le_lem_10 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_16 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : towerBound → Δ} (hV : Loc V) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.cone_2 P n a (fun ω => E ω + κ (V ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V = w.cone_2 P n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h7
  · rw [← (w.core P).convex_measure_iff_lem_276 hV, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
    congr 1
    have h := Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => polynomial_rings_lt_lem_106 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem CombinatoricsGraphNs232.convex_measure_le_lem_4176 {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : ConvexMeasureNs10) :
    ω.ConvexMeasureNs2124 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.primeDef_126 P (x ⊞₂ x')) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, h_step_hyp_56812⟩ := w.card_le_lem_90 hx hx' hδ hS hS'
  refine (h_step_hyp_56812 ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.primeDef_126 P (x ⊞₂ x')) (w.A.primeDef_126 P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P x') ≤ e + e' + 4 * δ := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    have := w.core_arithmetic_le_of_prime_lem_46 P y x
    have := w.core_arithmetic_le_of_prime_lem_46 P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) _
    _ ≤ _ := by linarith

theorem convex_measure_le_lem_4372 {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have h_step_hyp_61424 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (pow_pos h_step_hyp_61424 20) hΛ
  have h_step_hyp_13094 : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ h_le_hyp_6862]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right h_step_hyp_13094 (by positivity)
      _ = X ^ 20 := by ring
  linarith

end AnalyticZeroFree
