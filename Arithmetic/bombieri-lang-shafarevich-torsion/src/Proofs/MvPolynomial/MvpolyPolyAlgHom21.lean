import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.NumberField.NumberFieldMvpolyPolyNeZero4

namespace aux_sym_4033.aux_sym_7037
open MvPolynomial

theorem aux_lem_21811 : mvpolyEventuallyFilterDef_2 → AuxNs1919 := by
  intro _ b ι K _ _ _ τ u v ⟨R, ⟨a, ha, e⟩, z, n, _⟩
  obtain ⟨p, q⟩ := AuxNs4347.ev τ u R
  refine AuxNs4347.aux_decl_21 (aeval fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Polynomial K).toRingHom C (fun o => o.elim 1 X) τ u
    (map_one _) (aeval_X _ _) (fun i => aeval_X _ _) a ha e (fun r => n (q.symm.trans ?_)) (p.trans z)
  rw [show aeval (fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ)) R = 0 from r, Polynomial.derivative_zero, Polynomial.eval_zero]

end aux_sym_4033.aux_sym_7037
