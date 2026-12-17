import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe27
import Proofs.MvPolynomial.MvpolyPolyLinearMap11

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_9728.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem aux_sym_9991 : algHomComplexDef_11 := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h => ⟨fun B k r i ar A Y a b hy =>
  aux_sym_4392 h aux_sym_924 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  rw [aux_sym_8743, ← e₀] at i
  obtain ⟨Q, q0, -, aux_sym_1492, aux_sym_4257⟩ := aux_decl_78 (aux_lem_4905 aux_sym_924 mem_of_complex_lem_17) i
  refine (W.MvpolyPolyNs67.complex_iff_lem_17 _ _ _ _ _).2 ⟨Q, aux_sym_1492, fun y m => ?_, fun τ p t z => ?_⟩
  · obtain ⟨χ, c1, c2⟩ := hy y m
    have := congrArg χ.toRingHom aux_sym_4257
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, e₀] at this
    rw [← c1, ← c2, ← this]
    congr 1
    exact ringHom_ext (fun a => by simp [aux_sym_4731]) fun i => by simp [aux_sym_4731]
  obtain ⟨χ, c⟩ := ext (Polynomial.aeval r).toRingHom (RingHom.IsIntegral.tower_top Polynomial.C _ fun u => by
    rw [show (Polynomial.aeval r).toRingHom.comp Polynomial.C = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) R from
      RingHom.ext fun a => Polynomial.aeval_C r a]
    exact Algebra.IsIntegral.isIntegral u)
    (Polynomial.eval₂RingHom (eval₂Hom τ.toRingHom p) t) fun P w => by
      obtain ⟨G, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral r) w
      rw [map_mul, ← q0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      refine mul_eq_zero_of_left (.trans ?_ z) _
      congr 1
      exact ringHom_ext (fun a => (congrArg (eval₂Hom τ.toRingHom p) (map_C _ a)).trans (by simp; rfl))
        fun i => (congrArg (eval₂Hom τ.toRingHom p) (map_X _ i)).trans (by simp)
  have := ar τ χ fun a => by simpa [e₁] using c (.C (C a))
  rwa [show χ r = t by simpa using c .X, show χ ∘ x = p from funext fun i => by simpa [e₁] using c (.C (X i))] at this,
  fun _ _ => aux_exists_lem_160 h⟩⟩

end aux_sym_6671.aux_sym_9728.A
