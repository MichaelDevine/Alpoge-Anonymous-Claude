module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart3
public import Proofs.ConvexMeasure.HeightsCoreArithmeticLe
import Proofs.ConvexMeasure.ConvexMeasureNs182ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs182CardLe20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_exp_lem_8 {Z Z₂ : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (h₂ : R.ConvexMeasureNs52 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.IsAbsEqPred2 (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → convexMeasureDef_416, (∀ α, R.IsAbsEqPred2 (Q α) (Z α) (Z₃ α) ∧ R.IsAbsEqPred2 (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.ConvexMeasureNs52 (s.piecewise Z₃ Z) z ∧ R.ConvexMeasureNs52 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, mvpoly_poly_coeff_le_lem_92, IsConvexMeasureExistsPred82, h_step_hyp_23534⟩ := ConvexMeasureNs182.convex_measure_subset_of_exp_lem h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨mvpoly_poly_coeff_le_lem_92 α, ConvexMeasureNs182.core_arithmetic_prop_of_prime_lem_2 (ConvexMeasureNs182.witt_subspace_eq_lem_34 (hc α)) (mvpoly_poly_coeff_le_lem_92 α)⟩,
    fun s => ⟨IsConvexMeasureExistsPred82 s s.subset_univ, h_step_hyp_23534 s s.subset_univ⟩⟩

end ConvexMeasureNs2052

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

theorem convex_measure_eventually_lem_8 {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → convexMeasureDef_416}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) → W.CoreArithmeticNs3170 𝔖 P → (∀ α, TowerConstants R 𝔖 (z α)) → R.ConvexMeasureNs52 Z z →
      R.ConvexMeasureNs52 Z₂ z → (∀ α, R.IsAbsEqPred2 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (convexMeasureDef_292 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (convexMeasureDef_292 o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [ConvexMeasureNs182.convex_measure_exists_lem_80 (32 * R.n * T * W.matrix_linear_ne_zero_lem_38) (64 * R.n ^ 2 * W.matrix_linear_ne_zero_lem_38)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.matrix_linear_ne_zero_lem_38))) hη] with r ⟨δ, prop_fld_1244, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, hC⟩ := ConvexMeasureNs2052.convex_measure_prop_of_exp_lem_8 h h₂ _ (fun α => ConvexMeasureNs678.exp_eventually_lem_22 hP (h.2.1 α) (k α)) hc
  have prop_fld_1140 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.matrix_linear_ne_zero_lem_38)) = √(Fintype.card σ * (T ^ 2 * W.matrix_linear_ne_zero_lem_38)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := ConvexMeasureNs182.convex_measure_prop_of_card_lem_24 W hP hg hz o k (fun s => (hC s).1) (fun α => (mvpoly_poly_coeff_le_lem_92 α).1) hk prop_fld_1244 prop_fld_1140 (by positivity) he
  have right := ConvexMeasureNs182.convex_measure_prop_of_card_lem_24 W hP hg hz o k (fun s => (hC s).2) (fun α => (mvpoly_poly_coeff_le_lem_92 α).2) hk prop_fld_1244 prop_fld_1140 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
