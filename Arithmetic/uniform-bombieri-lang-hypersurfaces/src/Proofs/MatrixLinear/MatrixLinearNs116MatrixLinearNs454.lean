import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2664

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

private def MatrixLinearNs454 (U : MatrixLinearNs626 X n) (a : ℕ) (φ : X → ℝ) : Prop := ∃ c > (0 : ℝ), ∃ M : ℝ,
  ∀ ξ r σ, U.IsDiffOnDiffMemPred (ball ξ r) σ → r ≤ c * artin_galois_eq_lem_56 U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M

private theorem MatrixLinearNs454.mono {a b : ℕ} {φ : X → ℝ} (h : MatrixLinearNs454 U a φ) (hab : a ≤ b) : MatrixLinearNs454 U b φ := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨K, hK, hle⟩ := polynomial_rings_exists_lem_504 U.Δ hab
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨c / K, by positivity, M, fun ξ r σ hσ hr => h ξ r σ hσ (hr.trans ?_)⟩
  calc c / K * artin_galois_eq_lem_56 U.Δ ξ ^ b ≤ c / K * (K * artin_galois_eq_lem_56 U.Δ ξ ^ a) := by
        gcongr
        exact hle ξ
    _ = _ := by field_simp

private theorem matrix_linear_eq_lem_3962 (a : ℕ) : MatrixLinearNs454 U a 0 := ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ => by simp⟩

private theorem MatrixLinearNs454.add {a : ℕ} {φ ψ : X → ℝ} (h : MatrixLinearNs454 U a φ) (h' : MatrixLinearNs454 U a ψ) :
    MatrixLinearNs454 U a (φ + ψ) := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨c', hc', M', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', M + M', fun ξ r σ hσ hr ζ hζ => ?_⟩
  have h0 : 0 ≤ artin_galois_eq_lem_56 U.Δ ξ ^ a := pow_nonneg (mvpoly_poly_iff_lem_110 _ _) _
  have h1 := h ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)) ζ hζ
  have h2 := h' ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)) ζ hζ
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem MatrixLinearNs454.smul {a : ℕ} {φ : X → ℝ} (h : MatrixLinearNs454 U a φ) (t : ℝ) : MatrixLinearNs454 U a (t • φ) := by
  obtain ⟨c, hc, M, h⟩ := h
  refine ⟨c, hc, |t| * M, fun ξ r σ hσ hr ζ hζ => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h ξ r σ hσ hr ζ hζ) (abs_nonneg t)

theorem abs_le_of_submodule_lem_6 (h_step_hyp_2702 : IsMvpolyPolyTotDegExistsPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ι : Type} [Finite ι] {B : ι → X → ℝ}
    (hB : ∀ i, U.ConvexMeasureAlgebraNs (B i)) : ∃ a : ℕ, 1 ≤ a ∧ ∀ φ ∈ Submodule.span ℝ (range B), ∃ c > (0 : ℝ), ∃ M : ℝ,
      ∀ ξ r σ, U.IsDiffOnDiffMemPred (ball ξ r) σ → r ≤ c * artin_galois_eq_lem_56 U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M := by
  have h1 : ∀ i, ∃ a, MatrixLinearNs454 U a (B i) := fun i => by
    refine Submodule.span_induction (p := fun φ _ => ∃ a, MatrixLinearNs454 U a φ) ?_ ⟨0, matrix_linear_eq_lem_3962 0⟩ ?_ ?_ (hB i)
    · intro φ hφ
      obtain ⟨a, c, hc, h⟩ := h_step_hyp_2702 n X U φ hU hφ
      exact ⟨a, c, hc, 1, h⟩
    · rintro φ ψ - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨max a b, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
    · rintro t φ - ⟨a, ha⟩
      exact ⟨a, ha.smul t⟩
  choose a ha using h1
  obtain ⟨b, hb⟩ := Finite.bddAbove_range a
  refine ⟨b + 1, Nat.le_add_left _ _, fun φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun φ _ => MatrixLinearNs454 U (b + 1) φ) ?_ (matrix_linear_eq_lem_3962 _)
    (fun _ _ _ _ => MatrixLinearNs454.add) (fun t _ _ h => h.smul t) hφ
  rintro _ ⟨i, rfl⟩
  exact (ha i).mono ((hb (mem_range_self i)).trans (Nat.le_succ _))

end MatrixLinearNs2664

end Arithmetic2.MilnorWood.MatrixLinearNs116
