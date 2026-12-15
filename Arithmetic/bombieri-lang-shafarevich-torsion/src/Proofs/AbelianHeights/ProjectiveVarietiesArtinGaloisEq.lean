import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.AbelianHeights.PolynomialRingsNs2102Fin

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem artin_galois_eq_lem_1786 : ∀ a b, Szpiro a b → ArtinGaloisNs1736 a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    SmoothHypersurfaces.PolynomialRingsNs2102.fin (SmoothHypersurfaces.PolynomialRingsNs2102.matrix_linear_prop_lem_2132 _)
  refine ⟨(hf.finite_subsets.image fun G => IsAbsExistsPred10 (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end ProjectiveVarieties
