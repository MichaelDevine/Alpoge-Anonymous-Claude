module

public import Proofs.Convex.ConvexMatrixEuclidean2
public import Proofs.Matrix.MatrixTendstoEventually19
import Proofs.Matrix.MatrixEuclideanTendstoLt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs2244

theorem matrix_euclidean_le_of_filter_lem (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : aux_sym_9784 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), AuxNs3507 r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (aux_sym_5631 1 (fun k => (aux_sym_9899 (n j) j (b k).c).up (-(b k).h))
          (fun i => (aux_sym_9899 (n j) j (a i).c).up (a i).h) m).ex F 1) aux_sym_265
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (aux_sym_265 : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have h_step_45126 : AuxNs641 (aux_sym_265 : Filter ℕ) (euclideanLogCardDef n e) := fun c => (filter_lem_18 n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := exists_of_eventually_filter_lem_4 F aux_sym_265 one_pos (euclideanLogCardDef n e) (euclideanLogCardDef n e) h_step_45126 h_step_45126 fun c k =>
      ⟨_, ((tendsto_nhds_of_euclidean_lem F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ aux_sym_444 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    tendsto_nhds_of_matrix_lem_16 F he hn hle hr⟩
  · exact le_of_matrix_filter_lem F n e hr m hθ (fun k => aux_sym_4251 θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact aux_sym_4251 θ _)
  · exact le_of_matrix_filter_lem F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact aux_sym_4251 θ _)
      fun i => aux_sym_4251 θ (a i)
  · exact tendsto_nhds_unique (AuxNs1708.aux_sym_62 F hr ξ ζ) ((tendsto_nhds_of_euclidean_lem F he hn ξ ζ).mono_left hle)

end aux_sym_4249.AuxNs65
