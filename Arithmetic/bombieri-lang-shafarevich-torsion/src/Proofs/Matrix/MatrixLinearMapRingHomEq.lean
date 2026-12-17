import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.NumberField.NumberFieldMatrixComplex2
import Proofs.Scheme.SchemeMvpolyMatrixEq2
import Proofs.Matrix.MatrixLinearMapRingHomEq4

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
  {j' : V (Fin g') →+ AuxStruct232 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {π' : aux_sym_9092 (Fin g') →+ AuxNs372.AuxStruct92 B}

theorem aux_sym_3305.aux_sym_299 (h : aux_sym_3305 A X π) (h' : aux_sym_3305 B Y π') {ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g')}
    (l : matrixComplexDef_58 X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 B, AuxNs6412 φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.aux_sym_5420
  obtain ⟨j', t', p'⟩ := h'.aux_sym_5420
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.aux_lem_29120
  obtain ⟨P', hP'⟩ := t'.sg.aux_lem_29120
  have e1 : ∀ a, P'.symm (N *ᵥ P (aux_sym_152 a)) = aux_sym_152 (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : AuxStruct232 A e →+ AuxStruct232 B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.aux_sym_1139)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := aux_eq_lem_1763 one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (injective_of_ring_hom_lem_3 A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := aux_lem_11204 f fun σ s => t.aux_decl_23 t' Y.aux_sym_5355 (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => injective_of_ring_hom_lem_3 B e rfl (by rw [b, p, hf, e1, p'])⟩

end aux_sym_4240.aux_sym_7528

end
