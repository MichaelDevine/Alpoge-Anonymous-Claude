import Proofs.MatrixLinear.MatrixLinearNs1066PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.MatrixLinearNs1066
open MvPolynomial Module Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (AlgebraicNumbers)

variable {D D' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : IsPolynomialRingsEqPred490 D'.n ℝ}
theorem matrix_linear_prop_lem_2 (fib : MvpolyPolyIdealStruct148) (abs_subset_lem : F.IsAbsMemPred16) (pd : ArtinGaloisNs40) (lp : IsMatrixLinearIffPred88) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (sp : IsMvpolyPolyExistsPred266) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (cen : ad D'.L ℝ z * submoduleMatrixMatrixDef_2 α = 0 ∧ D'.deriv_sum_eq_of_coeff_lem (D'.submoduleDef_14 z) = ⊥) (mem : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : CoreArithmeticNs2402) η, FiniteDimensional ℚ k → 0 ≤ η → CoreArithmeticNs1650 k η (C.θ 3 y) → ∃ k' : CoreArithmeticNs2402, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ CoreArithmeticNs1650 k' (c * (η + 1)) (C'.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) := by
  obtain ⟨E, e, combinatorics_graph_eq_lem_5482⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, matrixLinearDef_1292⟩ := (complex_analytic_eq_lem_166 D D' E e combinatorics_graph_eq_lem_5482).1 U α
  have h_eq_hyp_3632 := ((complex_analytic_eq_lem_166 D D' E e combinatorics_graph_eq_lem_5482).2.2 U α G matrixLinearDef_1292).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (abs_subset_lem D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨val_le_lem_230, matrix_linear_iff_lem_120⟩ := matrix_linear_prop_lem_2202 lie cen cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, polynomial_rings_prop_lem_664⟩ := mvpoly_poly_le_of_submodule_lem D D' E e combinatorics_graph_eq_lem_5482 C C' 3 U α G y₁ _ three_pos dvd_rfl matrix_linear_iff_lem_120 matrixLinearDef_1292
  replace polynomial_rings_prop_lem_664 := polynomial_rings_prop_lem_664 cm val_le_lem_230
  have f1 := abs_le_lem_6 (z := z) e lp combinatorics_graph_eq_lem_5482 h_eq_hyp_3632 y₁
  have f2 : ∀ y ∈ D.X, card_abs_prod_le_lem e y (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ∈ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 3) (E.submoduleAbsDef G (card_abs_prod_le_lem e y₁ (submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z))) := fun y hy => by
    refine WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ ⟨(combinatorics_graph_eq_lem_5482.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [convex_measure_ne_of_zmod_lem_2, h_eq_hyp_3632, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 3) (E.submoduleAbsDef G (card_abs_prod_le_lem e y₁ (submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z))) = W at t2 polynomial_rings_prop_lem_664 f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, core_arithmetic_ne_zero_lem_70⟩ : ∃ (π : IsPolynomialRingsEqPred490 E.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ) (π' : IsPolynomialRingsEqPred490 E.n ℝ → IsPolynomialRingsEqPred490 D'.n ℝ), (∀ x x', π (card_abs_prod_le_lem e x x') = x ∧
      π' (card_abs_prod_le_lem e x x') = x') ∧ (∀ w, card_abs_prod_le_lem e (π w) (π' w) = w) ∧
        artin_galois_exists_lem_240 e (C.θ 3) (C'.θ 3) = fun w => sumDef_8 (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨matrix_linear_eq_lem_8066 e x x', matrix_linear_exists_lem_1056 e x x'⟩, abs_eq_lem_1460 e, matrix_linear_eq_lem_4058 e _ _⟩
  rw [core_arithmetic_ne_zero_lem_70] at polynomial_rings_prop_lem_664 t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (combinatorics_graph_eq_lem_5482.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := matrix_linear_prop_of_matrix_lem fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW polynomial_rings_prop_lem_664 fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (card_abs_prod_le_lem e x x')).2 ⟨(combinatorics_graph_eq_lem_5482.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem finrank_exists_lem_2 (fib : MvpolyPolyIdealStruct148) (abs_subset_lem : F.IsAbsMemPred16) (pd : ArtinGaloisNs40) (lp : IsMatrixLinearIffPred88) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (sp : IsMvpolyPolyExistsPred266) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (cen : ad D'.L ℝ z * submoduleMatrixMatrixDef_2 α = 0 ∧ D'.deriv_sum_eq_of_coeff_lem (D'.submoduleDef_14 z) = ⊥) (mem : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.ArtinGaloisNs846 k' (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ∧ C'.PolynomialRingsNs56 k' (submoduleMatrixMatrixDef_2 α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := matrix_linear_prop_lem_2 fib abs_subset_lem pd lp complex_analytic_eq_lem_166 sp mvpoly_poly_le_of_submodule_lem C C' lie cen mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, matrix_linear_le_lem_842, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, s', s1, polynomial_rings_exists_lem_690⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, polynomial_rings_eq_lem_4406, mvpoly_poly_eq_lem_1986 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(polynomial_rings_exists_lem_690 i).1, (polynomial_rings_exists_lem_690 i).2.1, fun σ => ((polynomial_rings_exists_lem_690 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (polynomial_rings_exists_lem_690 i).1 (polynomial_rings_exists_lem_690 j).1

theorem matrix_linear_le_lem_12 (fib : MvpolyPolyIdealStruct148) (abs_subset_lem : F.IsAbsMemPred16) (pd : ArtinGaloisNs40) (lp : IsMatrixLinearIffPred88) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (sp : IsMvpolyPolyExistsPred266) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) : IsFinrankExistsPred132 :=
  fun _ _ C C' _ _ h => finrank_exists_lem_2 fib abs_subset_lem pd lp complex_analytic_eq_lem_166 sp mvpoly_poly_le_of_submodule_lem C C' h.lie h.cen h.mem

end PureShimura.Top.MatrixLinearNs1066
