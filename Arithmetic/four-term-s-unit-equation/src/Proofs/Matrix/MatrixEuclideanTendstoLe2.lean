module

public import Proofs.Convex.ConvexMatrixEuclidean
public import Proofs.Matrix.MatrixTendstoEventuallyLe8
import Proofs.Matrix.MatrixEuclideanTendstoLt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem matrix_euclidean_le_of_filter_lem (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : aux_sym_9784 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), AuxNs3507 r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (aux_sym_5631 1 (fun k => (aux_sym_9899 (n j) j (b k).c).up (-(b k).h))
          (fun i => (aux_sym_9899 (n j) j (a i).c).up (a i).h) m).ex F 1) aux_sym_265
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (aux_sym_265 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h_step_19792 : AuxNs641 (aux_sym_265 : Filter ℕ) (AuxNs2244.euclideanLogCardDef n e) := fun ξ => (AuxNs2244.filter_lem_18 n e ξ).mono_left hhy
  have h_step_16059 := fun ξ ζ => (AuxNs2244.tendsto_nhds_of_euclidean_lem F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := exists_of_eventually_filter_lem_4 F aux_sym_265 one_pos (AuxNs2244.euclideanLogCardDef n e) (AuxNs2244.euclideanLogCardDef n e) h_step_19792 h_step_19792
    fun ξ ζ => ⟨_, (h_step_16059 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ aux_sym_444 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.aux_sym_62 F ξ ζ) (h_step_16059 ξ ζ)⟩,
    fun b a m hb ha => AuxNs2244.tendsto_nhds_of_matrix_lem_16 F he hn hhy hr b a m hb ha⟩
  · refine AuxNs2244.le_of_matrix_filter_lem F n e hr m hθ (fun _ => AuxNs2244.aux_sym_4251 θ _) ?_
    rintro (_ | i)
    exacts [rfl, AuxNs2244.aux_sym_4251 θ _]
  · refine AuxNs2244.le_of_matrix_filter_lem F n e hr m hθ ?_ fun _ => AuxNs2244.aux_sym_4251 θ _
    rintro (_ | k)
    exacts [rfl, AuxNs2244.aux_sym_4251 θ _]

end aux_sym_4249.AuxNs65
