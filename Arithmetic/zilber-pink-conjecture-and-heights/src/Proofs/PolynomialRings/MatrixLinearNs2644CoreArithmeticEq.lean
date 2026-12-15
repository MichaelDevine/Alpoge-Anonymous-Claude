import Proofs.PolynomialRings.MatrixLinearNs2644ArtinGalois864
import Proofs.PolynomialRings.PolynomialRingsNs882ContMeasurableNorm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.MatrixLinearNs2644
open MvPolynomial PureShimura.Z PureShimuraBounds.PolynomialRingsNs274
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 Indep)

theorem core_arithmetic_eq_lem_17752 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsArtinGaloisExistsPred554 := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := PolynomialRingsNs882.polynomial_rings_le_lem_772 κ x f R g fun n => (polynomial_rings_le_lem_1868 n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (artinGaloisDef_260 AlgebraicNumbers ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have tot_deg_exists_of_mvpoly_poly_lem_8 : ∀ j, x j ∈ AlgebraicNumbers := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen AlgebraicNumbers (ht.comp e e.injective) fun i => ⟨x i, tot_deg_exists_of_mvpoly_poly_lem_8 i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => submoduleZmodDef_2 (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (tot_deg_exists_of_mvpoly_poly_lem_8 j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (tot_deg_exists_of_mvpoly_poly_lem_8 j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (tot_deg_exists_of_mvpoly_poly_lem_8 j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : CoreArithmeticNs1418.absDef_436 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (polynomial_rings_le_lem_1868 _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ AlgebraicNumbers).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), polynomial_rings_eq_lem_2022 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, artinGaloisDef_864 G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

end PureShimuraBounds.Z.MatrixLinearNs2644
