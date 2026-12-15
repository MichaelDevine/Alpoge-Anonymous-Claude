module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart13
public import Proofs.ConvexMeasure.HeightsCoreArithmeticLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs182ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs182CardLe20Part2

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
  obtain ⟨C, -, hC, h1, h2⟩ := ConvexMeasureNs182.convex_measure_subset_of_exp_lem h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, ConvexMeasureNs182.core_arithmetic_prop_of_prime_lem_2 (ConvexMeasureNs182.witt_subspace_eq_lem_34 (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end ConvexMeasureNs2052

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

theorem convex_measure_eventually_lem_8 {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → convexMeasureDef_416},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) → W.CoreArithmeticNs3170 𝔖 P → (∀ α, TowerConstants R 𝔖 (z α)) →
      R.ConvexMeasureNs52 Z z → R.ConvexMeasureNs52 Z₂ z → (∀ α, R.IsAbsEqPred2 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (convexMeasureDef_292 o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (convexMeasureDef_292 o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [ConvexMeasureNs182.convex_measure_exists_lem_80 (32 * R.n * T * W.matrix_linear_ne_zero_lem_38) (64 * R.n ^ 2 * W.matrix_linear_ne_zero_lem_38)
    (M := √(N * (T ^ 2 * W.matrix_linear_ne_zero_lem_38))) (by positivity) hη] with r ⟨δ, prop_fld_1244, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have matrix_eq_zero_lem_168 := (R.matrix_eq_zero_lem_168.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, h_ne_hyp_424⟩ := ConvexMeasureNs2052.convex_measure_prop_of_exp_lem_8 h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [ConvexMeasureNs678.exp_eventually_lem_22 hP (h.2.1 α) ⌊r * T⌋₊, hP, matrix_eq_zero_lem_168] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.matrix_linear_ne_zero_lem_38)) = √(N * (T ^ 2 * W.matrix_linear_ne_zero_lem_38)) * r := by
    rw [show N * ((r * T) ^ 2 * W.matrix_linear_ne_zero_lem_38) = N * (T ^ 2 * W.matrix_linear_ne_zero_lem_38) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (ConvexMeasureNs182.convex_measure_prop_of_card_lem_24 W hP hg hz o k (fun s => (h_ne_hyp_424 s).1)
    (fun α => (hc₃ α).1) hk prop_fld_1244 (by linarith) (by positivity) (hs ▸ he))
    (ConvexMeasureNs182.convex_measure_prop_of_card_lem_24 W hP hg hz o k (fun s => (h_ne_hyp_424 s).2) (fun α => (hc₃ α).2) hk prop_fld_1244
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
