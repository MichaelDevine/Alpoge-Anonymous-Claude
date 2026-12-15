module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix
import Proofs.TensorLiouville.TensorLiouvilleNs74SqrtLt10

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open TensorLiouvilleNs74

theorem euclid_matrix_le_of_log_lem (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : PolynomialRingsNs2058 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), CoreArithmeticNs2054 r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (poly_exists_lem_16 1 (fun k => (IsTensorLiouvillePropPred10 (n j) j (b k).c).up (-(b k).h))
          (fun i => (IsTensorLiouvillePropPred10 (n j) j (a i).c).up (a i).h) m).ex F 1) polynomial_rings_prop_lem_16
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (polynomial_rings_prop_lem_16 : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have h_coeff_eq_hyp_48 : CombinatoricsGraphNs74 (polynomial_rings_prop_lem_16 : Filter ℕ) (euclidLogCardDef n e) := fun c => (norm_abs_eq_lem_12 n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := tensor_liouville_prop_lem_150 F polynomial_rings_prop_lem_16 one_pos (euclidLogCardDef n e) (euclidLogCardDef n e) h_coeff_eq_hyp_48 h_coeff_eq_hyp_48 fun c k =>
      ⟨_, ((tendsto_exp_eq_of_euclid_lem F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ val_fld_48 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    tendsto_eq_of_matrix_lem_16 F he hn hle hr⟩
  · exact tensor_liouville_le_of_matrix_lem_4 F n e hr m hθ (fun k => matrix_mem_of_euclid_lem θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact matrix_mem_of_euclid_lem θ _)
  · exact tensor_liouville_le_of_matrix_lem_4 F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact matrix_mem_of_euclid_lem θ _)
      fun i => matrix_mem_of_euclid_lem θ (a i)
  · exact tendsto_nhds_unique (TensorLiouvilleNs54.mvpoly_poly_eq_lem F hr ξ ζ) ((tendsto_exp_eq_of_euclid_lem F he hn ξ ζ).mono_left hle)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
