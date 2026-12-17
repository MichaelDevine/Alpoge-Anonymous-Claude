import Proofs.Scheme.SchemeMatrixRingHomEq2
import Proofs.Complex.RingHomComplexExpExists

set_option autoImplicit false

theorem aux_sym_9716.P.aux_sym_5201 : aux_sym_9716.auxDef_6681 := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K AuxNs4536.aux_sym_335 :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : AuxNs4536.aux_sym_335 →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := AuxNs4304.of_ring_hom_complex_lem_76 (aux_sym_9716.aux_sym_7835 A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := aux_sym_9716.P.AuxNs4574.aux_sym_288 F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
