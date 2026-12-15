module
public import Proofs.ConvexMeasure.HeightsPrime176Part2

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
  log_le_lem_80 A.toConvexMeasureNs210 hq h hρ v

theorem log_le_lem_218 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (primeDef_176 A (scheme_eq_lem_284 A l q l₁ l₂ ρ)) (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨h_step_hyp_52440, matrixDef_726⟩ := log_eq_lem_192 A.toConvexMeasureNs210 l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at h_step_hyp_52440 ⊢
  have S0 : 0 ≤ S := h_step_hyp_52440 ▸ sq_nonneg _
  have hF : PlacedTensorLiouville.CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) = √S := by
    rw [← h_step_hyp_52440, Real.sqrt_sq (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (log_le_lem_1538 hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hx 2
  have artin_galois_eq_lem_548 : ∀ v, S / 3 - √S * δ ≤ PlacedTensorLiouville.CoreArithmeticNs3666.tensorLiouvilleDef_126 (scheme_eq_lem_284 A l q l₁ l₂ ρ v) (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) :=
      fun v => by
    have e := PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v)
      (scheme_eq_lem_284 A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500 (convexMeasureDef_374 _ _ _ _ _), PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500 (convexMeasureDef_374 _ _ _ _ _), (matrixDef_726 v).2] at e
    have d := mul_le_mul_of_nonneg_left ((log_le_lem_204 (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => artin_galois_eq_lem_548 v).trans
    (sum_le_lem_760 (fun v => convex_measure_iff_lem_66 ρ _) (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.tensorLiouvilleDef_126, h_step_hyp_52440] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem convex_measure_prop_of_prime_lem_30 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : primeDef_176 A (fun v => y v ⊞₂ f v) = primeDef_176 A y ⊞₂ primeDef_176 A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.primeDef_126 P (y v ⊞₂ f v)) (A.primeDef_126 P (y v) ⊞₂ A.primeDef_126 P (f v)) ≤ 1)
    (h₂ : dist (A.primeDef_126 P (primeDef_176 A fun v => y v ⊞₂ f v)) (primeDef_274 A P fun v => A.primeDef_126 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.primeDef_126 P (primeDef_176 A y ⊞₂ primeDef_176 A f)) (A.primeDef_126 P (primeDef_176 A y) ⊞₂ A.primeDef_126 P (primeDef_176 A f)) ≤ 1)
    (h₄ : dist (A.primeDef_126 P (primeDef_176 A y)) (primeDef_274 A P fun v => A.primeDef_126 P (y v)) ≤ 1) :
    dist (primeDef_274 A P fun v => w v ⊞₂ A.primeDef_126 P (f' v)) (primeDef_274 A P w ⊞₂ A.primeDef_126 P u) ≤
      2 * ∑ v, dist (A.primeDef_126 P (y v)) (w v) + (6 + 3 * δ + dist (primeDef_176 A f) u) := by
  have red : ∀ a b, dist (A.primeDef_126 P a) (A.primeDef_126 P b) ≤ dist a b := fun a b => by
    simpa using (A.convex_measure_le_lem_2554 P).dist_le_mul a b
  have IsSumZmodLePred8 := fun z z' => (sum_le_of_inj_lem_14 (A.res P).mass P inj_lt_lem_28 z z' (0 : AlgebraicClosure (ZMod P))).1
  have sum_ne_zero_of_abs_lem : ∀ v, dist (w v ⊞₂ A.primeDef_126 P (f' v)) (A.primeDef_126 P (y v ⊞₂ f v)) ≤
      dist (A.primeDef_126 P (y v)) (w v) + δ + 1 := fun v => by
    have b := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (w v) (A.primeDef_126 P (f' v)) (A.primeDef_126 P (y v)) (A.primeDef_126 P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.primeDef_126 P (f' v)) (A.primeDef_126 P (y v) ⊞₂ A.primeDef_126 P (f v)) (A.primeDef_126 P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.primeDef_126 P (y v ⊞₂ f v)) (A.primeDef_126 P (y v) ⊞₂ A.primeDef_126 P (f v))]
  have s₁ : dist (primeDef_274 A P fun v => w v ⊞₂ A.primeDef_126 P (f' v)) (primeDef_274 A P fun v => A.primeDef_126 P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.primeDef_126 P (f' v)) (A.primeDef_126 P (y v ⊞₂ f v)) := IsSumZmodLePred8 _ _
  have s₂ : dist (primeDef_274 A P fun v => A.primeDef_126 P (y v)) (primeDef_274 A P w) ≤ ∑ v, dist (A.primeDef_126 P (y v)) (w v) := IsSumZmodLePred8 _ _
  have b₂ := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 P (primeDef_176 A y)) (A.primeDef_126 P (primeDef_176 A f)) (primeDef_274 A P w) (A.primeDef_126 P u)
  have t₁ := dist_triangle (A.primeDef_126 P (primeDef_176 A y)) (primeDef_274 A P fun v => A.primeDef_126 P (y v)) (primeDef_274 A P w)
  have t₂ := dist_triangle (A.primeDef_126 P (primeDef_176 A y ⊞₂ primeDef_176 A f)) (A.primeDef_126 P (primeDef_176 A y) ⊞₂ A.primeDef_126 P (primeDef_176 A f))
    (primeDef_274 A P w ⊞₂ A.primeDef_126 P u)
  have t₃ := dist_triangle (primeDef_274 A P fun v => A.primeDef_126 P (y v ⊞₂ f v)) (A.primeDef_126 P (primeDef_176 A fun v => y v ⊞₂ f v))
    (primeDef_274 A P w ⊞₂ A.primeDef_126 P u)
  have t₄ := dist_triangle (primeDef_274 A P fun v => w v ⊞₂ A.primeDef_126 P (f' v)) (primeDef_274 A P fun v => A.primeDef_126 P (y v ⊞₂ f v))
    (primeDef_274 A P w ⊞₂ A.primeDef_126 P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [sum_ne_zero_of_abs_lem 0, sum_ne_zero_of_abs_lem 1, sum_ne_zero_of_abs_lem 2, red (primeDef_176 A f) u]

end PlacedTensorLiouville.Heights
