import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.MatrixLinear.ArtinGaloisNs1838LinIndepDet

open MvPolynomial Filter Topology

namespace SmoothHypersurfaces

theorem ConvexMeasureEndsNs : IsMvpolyPolyEqPred100 → IsLinIndepMatrixDetLePred → IsMvpolyPolySumNeZeroPred := by
  intro artin_galois_le_lem_2234 gb n d r p c θ k A _ _ _ _ δ F m hF matrix_linear_le_lem_2338 ind
  have co : ∀ a α, (coeff_abs_eq_lem_2 (δ a) F).coeff α = δ a (F.coeff α) := fun a α => by
    classical
    rw [coeff_abs_eq_lem_2, coeff_sum, Finset.sum_eq_single α (fun β _ q => by rw [coeff_monomial, ite_eq_right q])
      (fun q => by rw [notMem_support_iff.1 q, map_zero, map_zero]; rfl), coeff_monomial, ite_eq_left rfl]
  have hd : ∀ a, (coeff_abs_eq_lem_2 (δ a) F).IsHomogeneous d := fun a α q => hF fun z => q ((co a α).trans ((congrArg (δ a) z).trans (map_zero _)))
  have s : ∀ φ : A →ₐ[k] ℂ, IsSmoothForm (map (φ : A →+* ℂ) F) := fun φ => ((artin_galois_le_lem_2234 n A F).2.2.2.2.2.1 ℂ φ).2.2.2.2 matrix_linear_le_lem_2338
  have lin : ∀ (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), θ (map (φ : A →+* ℂ) F) (∑ a, v a • map (φ : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F)) =
      ∑ a, v a • θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F)) := fun φ v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => map_smul _ _ _)
  have li : ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun a => θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F)) := fun φ =>
    Fintype.linearIndependent_iff.2 fun v z => congrFun (ind φ v ((m.ker _ _ ⟨hF.map _, s φ⟩
      ((homogeneousSubmodule (Fin n) ℂ d).sum_mem fun a _ => (homogeneousSubmodule (Fin n) ℂ d).smul_mem _ ((hd a).map _))).1 ((lin φ v).trans z)))
  refine ⟨fun φ => (gb _ _ _).2.1 (li φ), fun T l Φ φ h => ?_⟩
  have mvpolyPolyIdealDef_142 : ∀ G : MvPolynomial (Fin n) A, G.IsHomogeneous d → IsTendstoCoeffEventuallyPred d l (fun t => map (Φ t : A →+* ℂ) G) (map (φ : A →+* ℂ) G) := fun G q =>
    ⟨q.map _, .of_forall fun _ => q.map _, fun α => by
      simp only [coeff_map]
      exact h _⟩
  have matrix_linear_le_lem_368 := fun a b => m.cont T l _ _ _ _ _ _ (s φ) (mvpolyPolyIdealDef_142 F hF) (mvpolyPolyIdealDef_142 _ (hd a)) (mvpolyPolyIdealDef_142 _ (hd b))
  obtain ⟨e, e0, he⟩ := ArtinGaloisNs1838.low (y := fun t a => θ (map (Φ t : A →+* ℂ) F) (map (Φ t : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F))) matrix_linear_le_lem_368 (li φ)
  refine ⟨ArtinGaloisNs1838.lin_indep_det_tendsto_eventually_lem (y := fun t a => θ (map (Φ t : A →+* ℂ) F) (map (Φ t : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F))) matrix_linear_le_lem_368, c * e, mul_pos m.pos e0,
    he.mono fun t q Θ v z u => ?_⟩
  have artinGaloisDef_1108 : ∀ G : MvPolynomial (Fin n) A, G.IsHomogeneous d → MatrixLinearStruct96 d (fun t => map (Θ t : A →+* ℂ) G) 0 := fun G q =>
    ⟨fun α => by
      simp only [coeff_map]
      exact (u _).1, .of_forall fun _ => q.map _⟩
  obtain ⟨g, C, g1, g2, coreArithmeticDef_2204⟩ := (m.support p (fun t => map (Θ t : A →+* ℂ) F) (fun a t => map (Θ t : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F))
    (∑ a, v a • map (Θ 0 : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F)) 0 (artinGaloisDef_1108 F hF) (s _) (fun a => artinGaloisDef_1108 _ (hd a)) (fun α => by
      simp only [coeff_sum, coeff_smul, coeff_map, co, smul_eq_mul]
      exact (u _).2) ((gb _ _ _).2.1 (li _))).2 
    ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, (lin (Θ 0) v).symm⟩)
  have w : c * e * ‖v‖ ^ 2 ≤ c * ‖θ (map (Θ 0 : A →+* ℂ) F) (∑ a, v a • map (Θ 0 : A →+* ℂ) (coeff_abs_eq_lem_2 (δ a) F))‖ ^ 2 := by
    rw [lin, z, mul_assoc]
    exact mul_le_mul_of_nonneg_left (q v) m.pos.le
  exact ⟨g, C, g1, g2, coreArithmeticDef_2204.mono fun t o => (Real.exp_le_exp.2 (sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right w (sq_nonneg _))) _)).trans o⟩

end SmoothHypersurfaces
