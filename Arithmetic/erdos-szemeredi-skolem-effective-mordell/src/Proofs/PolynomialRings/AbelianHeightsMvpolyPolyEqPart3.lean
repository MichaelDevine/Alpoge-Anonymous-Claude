module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

theorem mvpoly_poly_eq_lem_714 : IsMvpolyPolyIdealExistsPred4 := by
  intro n I hI
  let M : Submonoid (MvPolynomial (Fin n) ℤ) :=
    (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial (Fin n) ℤ)
  have hdisj : Disjoint (I : Set (MvPolynomial (Fin n) ℤ)) M := by
    rw [Set.disjoint_left]
    intro x hx h_step_hyp_48178
    obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp h_step_hyp_48178
    exact nonZeroDivisors.ne_zero hc (hI c hx)
  obtain ⟨Q, hQ, hIQ, h_le_hyp_2852⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hIQ
  refine ⟨P, hP, fun c hc => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp h_le_hyp_2852 (hPQ hc)
    (Submonoid.mem_map.mpr ⟨c, mem_nonZeroDivisors_of_ne_zero h, rfl⟩)

end Arithmetic2.AbelianHeights
