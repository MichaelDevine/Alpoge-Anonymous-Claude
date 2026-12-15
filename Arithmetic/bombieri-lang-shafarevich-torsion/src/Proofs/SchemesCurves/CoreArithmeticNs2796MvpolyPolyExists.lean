import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesEq

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}

theorem CoreArithmeticNs1276.mvpoly_poly_exists_of_ideal_prime_lem (h : CoreArithmeticNs1276 A X π) (h' : CoreArithmeticNs1276 B Y π') {ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g')}
    (l : IsMatrixMatrixExistsPred6 X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 B, SchemesCurvesNs918 φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.matrix_linear_eq_lem_6810
  obtain ⟨j', t', p'⟩ := h'.matrix_linear_eq_lem_6810
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := t'.sg.polynomial_rings_prop_lem_1754
  have e1 : ∀ a, P'.symm (N *ᵥ P (linear_recurrence_eq_of_computable_lem a)) = linear_recurrence_eq_of_computable_lem (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : CoreArithmeticNs2664 A e →+ CoreArithmeticNs2664 B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.combinatorics_graph_eq_lem_462)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := schemes_curves_exists_lem_32 one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (inj_prop_lem_106 A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := artin_galois_mem_lem_454 f fun σ s => t.sum_eq_lem_4 t' Y.finrankDef_12 (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => inj_prop_lem_106 B e rfl (by rw [b, p, hf, e1, p'])⟩

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
