import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65
import Proofs.Matrix.MatrixDetLinIndep

open MvPolynomial Filter Topology

namespace aux_sym_4033

theorem AuxNs5154 : derivationMvpolyMatrixDef_4 → matrixDetLinIndepDef_8 → aux_sym_368 := by
  intro aux_sym_6682 gb n d r p c θ k A _ _ _ _ δ F m hF aux_sym_10448 ind
  have co : ∀ a α, (aux_decl_520 (δ a) F).coeff α = δ a (F.coeff α) := fun a α => by
    classical
    rw [aux_decl_520, coeff_sum, Finset.sum_eq_single α (fun β _ q => by rw [coeff_monomial, ite_eq_right q])
      (fun q => by rw [notMem_support_iff.1 q, map_zero, map_zero]; rfl), coeff_monomial, ite_eq_left rfl]
  have hd : ∀ a, (aux_decl_520 (δ a) F).IsHomogeneous d := fun a α q => hF fun z => q ((co a α).trans ((congrArg (δ a) z).trans (map_zero _)))
  have s : ∀ φ : A →ₐ[k] ℂ, mvpolyDef_82 (map (φ : A →+* ℂ) F) := fun φ => ((aux_sym_6682 n A F).2.2.2.2.2.1 ℂ φ).2.2.2.2 aux_sym_10448
  have lin : ∀ (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), θ (map (φ : A →+* ℂ) F) (∑ a, v a • map (φ : A →+* ℂ) (aux_decl_520 (δ a) F)) =
      ∑ a, v a • θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (aux_decl_520 (δ a) F)) := fun φ v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => map_smul _ _ _)
  have li : ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun a => θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (aux_decl_520 (δ a) F)) := fun φ =>
    Fintype.linearIndependent_iff.2 fun v z => congrFun (ind φ v ((m.ker _ _ ⟨hF.map _, s φ⟩
      ((homogeneousSubmodule (Fin n) ℂ d).sum_mem fun a _ => (homogeneousSubmodule (Fin n) ℂ d).smul_mem _ ((hd a).map _))).1 ((lin φ v).trans z)))
  refine ⟨fun φ => (gb _ _ _).2.1 (li φ), fun T l Φ φ h => ?_⟩
  have aux_sym_7125 : ∀ G : MvPolynomial (Fin n) A, G.IsHomogeneous d → eventuallyDef_16 d l (fun t => map (Φ t : A →+* ℂ) G) (map (φ : A →+* ℂ) G) := fun G q =>
    ⟨q.map _, .of_forall fun _ => q.map _, fun α => by
      simp only [coeff_map]
      exact h _⟩
  have aux_sym_1771 := fun a b => m.cont T l _ _ _ _ _ _ (s φ) (aux_sym_7125 F hF) (aux_sym_7125 _ (hd a)) (aux_sym_7125 _ (hd b))
  obtain ⟨e, e0, he⟩ := aux_sym_6390.low (y := fun t a => θ (map (Φ t : A →+* ℂ) F) (map (Φ t : A →+* ℂ) (aux_decl_520 (δ a) F))) aux_sym_1771 (li φ)
  refine ⟨aux_sym_6390.det_complex_lem_4 (y := fun t a => θ (map (Φ t : A →+* ℂ) F) (map (Φ t : A →+* ℂ) (aux_decl_520 (δ a) F))) aux_sym_1771, c * e, mul_pos m.pos e0,
    he.mono fun t q Θ v z u => ?_⟩
  have aux_sym_7426 : ∀ G : MvPolynomial (Fin n) A, G.IsHomogeneous d → aux_decl_578 d (fun t => map (Θ t : A →+* ℂ) G) 0 := fun G q =>
    ⟨fun α => by
      simp only [coeff_map]
      exact (u _).1, .of_forall fun _ => q.map _⟩
  obtain ⟨g, C, g1, g2, aux_sym_8244⟩ := (m.support p (fun t => map (Θ t : A →+* ℂ) F) (fun a t => map (Θ t : A →+* ℂ) (aux_decl_520 (δ a) F))
    (∑ a, v a • map (Θ 0 : A →+* ℂ) (aux_decl_520 (δ a) F)) 0 (aux_sym_7426 F hF) (s _) (fun a => aux_sym_7426 _ (hd a)) (fun α => by
      simp only [coeff_sum, coeff_smul, coeff_map, co, smul_eq_mul]
      exact (u _).2) ((gb _ _ _).2.1 (li _))).2 
    ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, (lin (Θ 0) v).symm⟩)
  have w : c * e * ‖v‖ ^ 2 ≤ c * ‖θ (map (Θ 0 : A →+* ℂ) F) (∑ a, v a • map (Θ 0 : A →+* ℂ) (aux_decl_520 (δ a) F))‖ ^ 2 := by
    rw [lin, z, mul_assoc]
    exact mul_le_mul_of_nonneg_left (q v) m.pos.le
  exact ⟨g, C, g1, g2, aux_sym_8244.mono fun t o => (Real.exp_le_exp.2 (sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right w (sq_nonneg _))) _)).trans o⟩

end aux_sym_4033
