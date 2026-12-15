import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.ArtinGaloisNs1274MatrixLinearExists

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs1274
open MvPolynomial Set

theorem mvpoly_poly_exists_of_ideal_prime_lem {k L ι : Type} [Field k] [IsAlgClosed k] [Field L] [Fintype ι] (ψ : k →+* L) (y : ι → k) (n : ℕ) (t : L) (H : SmoothHypersurfaces.EffectiveForm.WittSubspaceNs1056 n (ψ ∘ y) t) : t ∈ ψ.range := by
  obtain ⟨a, a0, v, h⟩ := H
  choose P _ e using v
  obtain rfl : (fun i => ψ (aeval y (P i))) = a := funext fun i => (polynomial_rings_exists_lem_12 ψ y (P i)).trans (e i)
  exact matrix_linear_exists_of_poly_lem ψ (a := fun i => aeval y (P i)) (fun z => a0 (funext fun i => (congrArg ψ (congrFun z i)).trans (map_zero ψ))) h

theorem abelianHeightsDef_160 (grw : UniformPoints2.IsPolynomialRingsEventuallyPred18) : UniformPoints2.IsMvpolyPolyTotDegEventuallyPred := by
  intro k K _ _ _ _ _ φ ι _ y ψ
  clear_value ψ
  have al := mvpoly_poly_exists_of_ideal_prime_lem ψ y
  refine ⟨al, fun σ _ => ⟨fun n P ⟨a, h, e⟩ => ?_, fun e he Q => ?_⟩⟩
  · choose b hb using fun w => RingHom.mem_range.1 (al n _ (h w))
    obtain rfl : (fun w => ψ (b w)) = a := funext hb
    exact ⟨_, deg_ne_lem b, e.trans (witt_subspace_eq_lem_6 ψ b).symm⟩
  · have m : MapsTo ψ (range y ∪ range e) (range (ψ ∘ y) ∪ range (ψ ∘ e)) := fun x hx =>
      Or.imp (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) hx
    filter_upwards [Filter.eventually_ge_atTop Q.totalDegree, (Filter.eventually_all_finset Q.support.powerset).2 fun T _ =>
      ((grw ℂ ι (ψ ∘ y) (ψ (∑ α ∈ T, Q.coeff α))).2 (ψ ∘ e)).2 (mvpoly_poly_eq_lem_4 ψ m (he.isAlgebraic _))] with n d h
    obtain ⟨a, a1, a2⟩ := rep Q d
    refine ⟨fun w => ψ (a w), fun w => ?_, (congrArg (map ψ) a2).trans (witt_subspace_eq_lem_6 ψ a)⟩
    obtain ⟨T, t, u⟩ := a1 w
    exact (congrArg (fun x => SmoothHypersurfaces.EffectiveForm.WittSubspaceNs1056 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ x)) u).mpr (h T t)
end UniformPoints2.ArtinGaloisNs1274
