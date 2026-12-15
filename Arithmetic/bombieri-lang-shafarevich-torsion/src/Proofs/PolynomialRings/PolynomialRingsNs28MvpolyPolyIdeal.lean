module
public import Proofs.PolynomialRings.PolynomialRingsNs28InjStruct34

public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open Polynomial

private theorem mvpoly_poly_ideal_le_lem_32 (k : Type) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → (n : ℕ∞) ≤ M.height
  | 0, _, _ => by simp
  | n + 1, M, _ => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let P := M.map e
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hp : (P.comap C).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have : P.LiesOver (P.comap C) := ⟨rfl⟩
    rw [← e.height_map, Polynomial.height_eq_height_add_one (P.comap C) P, Nat.cast_add,
      Nat.cast_one]
    gcongr
    exact mvpoly_poly_ideal_le_lem_32 k n _ hp

theorem polynomial_rings_eq_lem_6538 : MvpolyPolyIdealStruct68 := by
  intro k _ d h h0 hu
  obtain ⟨M, hM, h_le_hyp_3720⟩ := Ideal.exists_le_maximal (Ideal.span {h})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hdim : ringKrullDim (MvPolynomial (Fin d) k) = d := by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  refine le_antisymm ?_ ?_
  · rw [← hdim]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h0)
  · calc ((d : ℕ∞) : WithBot ℕ∞) ≤ M.height := by
          exact_mod_cast mvpoly_poly_ideal_le_lem_32 k d M hM
      _ ≤ _ := Ideal.height_le_ringKrullDim_quotient_add_one
          (h_le_hyp_3720 (Ideal.mem_span_singleton_self h))

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
