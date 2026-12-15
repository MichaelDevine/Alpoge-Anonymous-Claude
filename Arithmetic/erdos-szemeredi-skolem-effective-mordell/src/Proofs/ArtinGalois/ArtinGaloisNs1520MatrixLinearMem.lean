import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone
import Proofs.AbelianHeights.ArtinGaloisNs2322UltraNormLe964

namespace ArtinGaloisNs790.ArtinGaloisNs1520

open NumberField IntermediateField ArtinGaloisNs2322
variable {p : ℕ} [hp : Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p}

variable (e) in
def matrix_linear_mem_of_mvpoly_poly_lem_134 : Ideal (𝓞 AlgebraicNumbers) where
  carrier := {x | ‖e x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖e ((a + b : 𝓞 AlgebraicNumbers) : AlgebraicNumbers)‖ < 1
    push_cast
    rw [map_add]
    exact norm_le_lem_964 ha hb
  zero_mem' := by simp
  smul_mem' := fun a b hb => by
    change ‖e ((a * b : 𝓞 AlgebraicNumbers) : AlgebraicNumbers)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (combinatorics_graph_le_of_fin_place_lem_2 e a) (norm_nonneg _) hb

instance : (matrix_linear_mem_of_mvpoly_poly_lem_134 e).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖e ((1 : 𝓞 AlgebraicNumbers) : AlgebraicNumbers)‖ < 1 := h
    simp at this
  · have h1 : ‖e ((a * b : 𝓞 AlgebraicNumbers) : AlgebraicNumbers)‖ < 1 := h
    push_cast at h1
    rw [map_mul, norm_mul] at h1
    by_contra h2
    have ⟨h3, h4⟩ := not_or.1 h2
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))

end ArtinGaloisNs790.ArtinGaloisNs1520
