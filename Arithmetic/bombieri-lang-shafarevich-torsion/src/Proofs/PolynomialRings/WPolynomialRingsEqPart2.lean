import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.PolynomialRingsNs1568TensorPower
set_option autoImplicit false

namespace ProjectiveVarieties.W
open MvPolynomial IsLocalRing SmoothHypersurfaces.EffectiveForm

theorem polynomial_rings_eq_lem_4584 : CoreArithmeticNs14 → IsComputableEqPred14 → MatrixLinearNs130 := by
  intro _ _ N A B _ _ _ ι I S ξ hI h0 h i
  let _ := ι.toAlgebra
  obtain ⟨n, hn⟩ := PolynomialRingsNs1568.sum_mem_of_ideal_lem_10 (Ideal.span (((I : Set (CombinatoricsGraphNs8 N A)) ∪ X '' S) ∪ C '' (maximalIdeal A : Set A)))
    (fun a u => Ideal.subset_span (Or.inr ⟨a, u, rfl⟩)) fun k _ φ x u => by_contra fun x0 => by
      obtain ⟨j, m, e⟩ := h k φ x ⟨x0, fun f v => u f (Ideal.subset_span (Or.inl (Or.inl v)))⟩
      exact e ((eval₂_X _ x j).symm.trans (u _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, m, rfl⟩)))))
  refine PolynomialRingsNs1568.ideal_exists_of_prime_lem I S ξ (fun f u m => h0 _ (hI f u m)) hn _ (fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩))
    (fun j m => Subring.subset_closure (Or.inr ⟨j, m, rfl⟩)) (fun z m => ?_) i
  refine (Subring.closure_le (t := (eval₂Hom ι ξ).range)).2 ?_ m
  rintro _ (⟨a, rfl⟩ | ⟨j, -, rfl⟩)
  exacts [⟨C a, eval₂_C ι ξ a⟩, ⟨X j, eval₂_X ι ξ j⟩]

end ProjectiveVarieties.W
