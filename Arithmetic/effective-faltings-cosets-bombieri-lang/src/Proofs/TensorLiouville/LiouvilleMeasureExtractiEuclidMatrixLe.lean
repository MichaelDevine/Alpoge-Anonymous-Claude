module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiExpLe656
import Proofs.TensorLiouville.TensorLiouvilleNs74SqrtLt10

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem euclid_matrix_le_of_log_lem (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : PolynomialRingsNs2058 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), CoreArithmeticNs2054 r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (poly_exists_lem_16 1 (fun k => (IsTensorLiouvillePropPred10 (n j) j (b k).c).up (-(b k).h))
          (fun i => (IsTensorLiouvillePropPred10 (n j) j (a i).c).up (a i).h) m).ex F 1) polynomial_rings_prop_lem_16
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (polynomial_rings_prop_lem_16 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h_step_hyp_22392 : CombinatoricsGraphNs74 (polynomial_rings_prop_lem_16 : Filter ℕ) (TensorLiouvilleNs74.euclidLogCardDef n e) := fun ξ => (TensorLiouvilleNs74.norm_abs_eq_lem_12 n e ξ).mono_left hhy
  have h_step_hyp_18170 := fun ξ ζ => (TensorLiouvilleNs74.tendsto_exp_eq_of_euclid_lem F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := tensor_liouville_prop_lem_150 F polynomial_rings_prop_lem_16 one_pos (TensorLiouvilleNs74.euclidLogCardDef n e) (TensorLiouvilleNs74.euclidLogCardDef n e) h_step_hyp_22392 h_step_hyp_22392
    fun ξ ζ => ⟨_, (h_step_hyp_18170 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ val_fld_48 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.mvpoly_poly_eq_lem F ξ ζ) (h_step_hyp_18170 ξ ζ)⟩,
    fun b a m hb ha => TensorLiouvilleNs74.tendsto_eq_of_matrix_lem_16 F he hn hhy hr b a m hb ha⟩
  · refine TensorLiouvilleNs74.tensor_liouville_le_of_matrix_lem_4 F n e hr m hθ (fun _ => TensorLiouvilleNs74.matrix_mem_of_euclid_lem θ _) ?_
    rintro (_ | i)
    exacts [rfl, TensorLiouvilleNs74.matrix_mem_of_euclid_lem θ _]
  · refine TensorLiouvilleNs74.tensor_liouville_le_of_matrix_lem_4 F n e hr m hθ ?_ fun _ => TensorLiouvilleNs74.matrix_mem_of_euclid_lem θ _
    rintro (_ | k)
    exacts [rfl, TensorLiouvilleNs74.matrix_mem_of_euclid_lem θ _]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
