module

public import Proofs.ConvexMeasure.HeightsPrime176

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev scheme_eq_lem_284 (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := matrixMatrixDef_14 ρ (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v)

theorem log_le_lem_204 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (scheme_eq_lem_284 A l q l₁ l₂ ρ v) (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  log_le_lem_80 _ hq h hρ v

theorem log_le_lem_218 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (primeDef_176 A (scheme_eq_lem_284 A l q l₁ l₂ ρ)) (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, core_arithmetic_eq_lem_15176⟩ := log_eq_lem_192 A.toConvexMeasureNs210 l (by omega : 2 ≤ q) h
  set u := convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂
  have up : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_176 A (scheme_eq_lem_284 A l q l₁ l₂ ρ)) ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem u + 3 * δ := by
    have := log_le_lem_1538 hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (convex_measure_eq_zero_lem_728 u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem u * δ ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (scheme_eq_lem_284 A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := convex_measure_le_lem_66 u (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v) (scheme_eq_lem_284 A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((log_le_lem_204 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (convex_measure_eq_zero_lem_728 u)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 u, CoreArithmeticNs3666.convex_measure_eq_lem_500 u, (core_arithmetic_eq_lem_15176 v).2, dist_comm] at h₁
    linarith
  have low := sum_le_lem_760 (f := scheme_eq_lem_284 A l q l₁ l₂ ρ) (fun v => convex_measure_iff_lem_66 ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (convex_measure_eq_zero_lem_728 u), abs_le_lem_16]
  have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) up 2
  nlinarith [one 0, one 1, one 2]

theorem convex_measure_prop_of_prime_lem_30 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : primeDef_176 A (fun v => y v ⊞₂ f v) = primeDef_176 A y ⊞₂ primeDef_176 A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.primeDef_126 P (y v ⊞₂ f v)) (A.primeDef_126 P (y v) ⊞₂ A.primeDef_126 P (f v)) ≤ 1)
    (h₂ : dist (A.primeDef_126 P (primeDef_176 A fun v => y v ⊞₂ f v)) (primeDef_274 A P fun v => A.primeDef_126 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.primeDef_126 P (primeDef_176 A y ⊞₂ primeDef_176 A f)) (A.primeDef_126 P (primeDef_176 A y) ⊞₂ A.primeDef_126 P (primeDef_176 A f)) ≤ 1)
    (h₄ : dist (A.primeDef_126 P (primeDef_176 A y)) (primeDef_274 A P fun v => A.primeDef_126 P (y v)) ≤ 1) :
    dist (primeDef_274 A P fun v => w v ⊞₂ A.primeDef_126 P (f' v)) (primeDef_274 A P w ⊞₂ A.primeDef_126 P u) ≤
      2 * ∑ v, dist (A.primeDef_126 P (y v)) (w v) + (6 + 3 * δ + dist (primeDef_176 A f) u) := by
  have red : ∀ x x', dist (A.primeDef_126 P x) (A.primeDef_126 P x') ≤ dist x x' := fun x x' => by
    simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul x x'
  have IsSumZmodLePred8 : ∀ z z', dist (primeDef_274 A P z) (primeDef_274 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (sum_le_of_inj_lem_14 (A.res P).mass P inj_lt_lem_28 z z' _).1
  have convexMeasureDef_462 : ∀ v, dist (A.primeDef_126 P (y v ⊞₂ f v)) (w v ⊞₂ A.primeDef_126 P (f' v)) ≤
      dist (A.primeDef_126 P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.primeDef_126 P (y v ⊞₂ f v)) (A.primeDef_126 P (y v) ⊞₂ A.primeDef_126 P (f v)) (w v ⊞₂ A.primeDef_126 P (f' v))
    linarith [convex_measure_eq_lem_7224 (A.primeDef_126 P (y v)) (A.primeDef_126 P (f v)) (w v) (A.primeDef_126 P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := IsSumZmodLePred8 (fun v => A.primeDef_126 P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.primeDef_126 P (f' v)
  have s₂ := IsSumZmodLePred8 (fun v => A.primeDef_126 P (y v)) w
  have s₃ := convex_measure_eq_lem_7224 (A.primeDef_126 P (primeDef_176 A y)) (A.primeDef_126 P (primeDef_176 A f)) (primeDef_274 A P w) (A.primeDef_126 P u)
  have s₄ := dist_triangle (A.primeDef_126 P (primeDef_176 A y)) (primeDef_274 A P fun v => A.primeDef_126 P (y v)) (primeDef_274 A P w)
  have s₅ := dist_triangle4 (primeDef_274 A P fun v => w v ⊞₂ A.primeDef_126 P (f' v)) (A.primeDef_126 P (primeDef_176 A y ⊞₂ primeDef_176 A f))
    (A.primeDef_126 P (primeDef_176 A y) ⊞₂ A.primeDef_126 P (primeDef_176 A f)) (primeDef_274 A P w ⊞₂ A.primeDef_126 P u)
  have s₆ := dist_triangle_left (primeDef_274 A P fun v => w v ⊞₂ A.primeDef_126 P (f' v)) (A.primeDef_126 P (primeDef_176 A y ⊞₂ primeDef_176 A f))
    (primeDef_274 A P fun v => A.primeDef_126 P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [convexMeasureDef_462 0, convexMeasureDef_462 1, convexMeasureDef_462 2, red (primeDef_176 A f) u]

end PlacedTensorLiouville.Heights
