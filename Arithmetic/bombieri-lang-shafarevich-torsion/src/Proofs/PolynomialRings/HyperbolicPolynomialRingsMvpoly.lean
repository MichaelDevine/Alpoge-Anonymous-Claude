import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace PolynomialRingsNs146

theorem polynomial_rings_prop_of_mvpoly_poly_lem_132 {F : Type} [Field F] (V : PolynomialRingsNs1224 F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.IsWittSubspacePropPred52 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_506 {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end PolynomialRingsNs146

open PolynomialRingsNs146 in
theorem abs_eq_lem_680 : IsCoreArithmeticEqPred444 := by
  intro h_step_hyp_30772 hC hHG k _ _ _ N G h_step_hyp_59874 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, matrix_linear_mem_lem_1702, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_506] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_hyp_686 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_step_hyp_59874 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have h_step_hyp_62672 : NoEntireCurve {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} := by
    intro f hf h_cont_hyp_40
    refine hG f hf fun z => ⟨(h_cont_hyp_40 z).1, fun g hg => ?_⟩
    have h := (h_cont_hyp_40 z).2 _ (h_mem_hyp_686 g hg)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨h_step_hyp_2966, m, ω, hω, hreg⟩ := hHG F V n hn matrix_linear_mem_lem_1702 h_step_hyp_62672
  have h_step_hyp_14776 : IsGeneralType F V.SchemesCurvesStruct8 n := ⟨h_step_hyp_2966, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, h_step_hyp_9788, h_step_hyp_28258, h_step_hyp_53822⟩ := h_step_hyp_30772 F V n hn h_step_hyp_14776 F
  refine h_step_hyp_28258 ((key G' e h_step_hyp_9788).1 fun x hx => h_step_hyp_53822 x.rep ?_)
  exact polynomial_rings_prop_of_mvpoly_poly_lem_132 V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end Arithmetic2.Hyperbolic
