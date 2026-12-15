import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.AbelianHeights.CoreArithmeticNs2540CoreArithmeticEq

namespace SmoothHypersurfaces.EffectiveForm
open MvPolynomial

theorem polynomial_rings_eq_lem_4832 : MvpolyPolyCardStruct76 → AbelianHeightsNs158 := by
  intro _ b ι K _ _ _ τ u v ⟨R, ⟨a, ha, e⟩, z, n, _⟩
  obtain ⟨p, q⟩ := CoreArithmeticNs2540.ev τ u R
  refine CoreArithmeticNs2540.ideal_exists_of_prime_lem (aeval fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Polynomial K).toRingHom C (fun o => o.elim 1 X) τ u
    (map_one _) (aeval_X _ _) (fun i => aeval_X _ _) a ha e (fun r => n (q.symm.trans ?_)) (p.trans z)
  rw [show aeval (fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ)) R = 0 from r, Polynomial.derivative_zero, Polynomial.eval_zero]

end SmoothHypersurfaces.EffectiveForm
