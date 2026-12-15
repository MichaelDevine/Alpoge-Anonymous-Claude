import Proofs.PolynomialRings.TLift
import Proofs.MatrixLinear.TCoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (Closed2 polynomial_rings_iff_lem_218)
open OptimalSubvarieties (zmodDef_96 co subsetEqualIndicator)

theorem polynomial_rings_dvd_lem_56 {κ : Type} (v : κ → ℂ) : ConvexMeasureNs1122 v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem log_height_finrank_exists_lem_10 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (combinatorics_graph_eq_lem_5482 : MatrixLinearStruct24 e) (abelian_heights_eq_lem_2914 : 3 ∣ M) {𝒮 h_step_hyp_3864} (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒮) (h_eq_hyp_3520 : OptimalSubvarieties.DetStruct (g + g) (r + r) M h_step_hyp_3864) (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲)
    (h_step_hyp_214 : OptimalSubvarieties.TensorLiouvilleNs16 (g + g) (r + r) M (core_arithmetic_eq_lem_20322 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {Θ : IsPolynomialRingsEqPred490 B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 h_step_hyp_7054} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ h_step_hyp_7054) (W) :
    Closed2 (B.X r ×ˢ B.X r) (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ p.1) (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ p.2)) W ↔
      Closed2 (B.X r ×ˢ B.X r) (polynomial_rings_iff_lem_218 fun p => CoreArithmeticNs3622.artin_galois_exists_lem_240 h_step_hyp_214.θ Θ (combinatoricsGraphDef_306 e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, mvpoly_poly_ideal_mem_lem_34⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ConvexMeasureNs1122 (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (OptimalSubvarieties.artin_galois_mem_lem_1248 _ u)
  have h_mem_hyp_3906 : ∀ T ∈ OptimalSubvarieties.absDef_574 _ _, ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲)) T, ConvexMeasureNs1122 (h_step_hyp_214.θ T) (h_step_hyp_214.θ Z) := fun T t Z u =>
    (h_step_hyp_214.sep T t Z u.1).2 (OptimalSubvarieties.artin_galois_mem_lem_1248 _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 h.1.1
  have polynomial_rings_not_lem_24 := fun p (h : p ∈ B.X r ×ˢ B.X r) => OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 h.2.1
  have convexMeasureDef_106 := fun p (h : p ∈ B.X r ×ˢ B.X r) => polynomial_rings_ne_zero_lem_20 (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have matrix_linear_ne_zero_lem_760 := fun p (h : p ∈ B.X r ×ˢ B.X r) => (combinatorics_graph_mem_lem_270 combinatorics_graph_eq_lem_5482).2 h
  have polynomial_rings_le_lem_1608 : ∀ p ∈ B.X r ×ˢ B.X r, co M (zmodDef_96 p.1.1 p.2.1) ≠ 0 := fun p h => OptimalSubvarieties.C.supp_abs_ne_lem (T := zmodDef_96 p.1.1 p.2.1) h_eq_hyp_3520 (matrix_linear_ne_zero_lem_760 p h).1
  have polynomial_rings_le_lem_1756 : ∀ p ∈ B.X r ×ˢ B.X r, Θ (tendstoDef_18 e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (matrix_linear_ne_zero_lem_760 p h).2
  have linear_recurrence_eq_lem_486 := fun p h => And.intro (n1 p h) (polynomial_rings_ne_zero_lem_20 (n0 _ h.2.1) (convexMeasureDef_106 p h))
  have linear_recurrence_eq_lem_500 := fun p h => And.intro (polynomial_rings_not_lem_24 p h) (polynomial_rings_ne_zero_lem_20 (n1 p h) (convexMeasureDef_106 p h))
  have linear_recurrence_eq_lem_320 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (polynomial_rings_ne_zero_lem_20 (n1 p h) (polynomial_rings_not_lem_24 p h)))
  have linear_recurrence_eq_lem_844 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (polynomial_rings_ne_zero_lem_20 (polynomial_rings_not_lem_24 p h) (convexMeasureDef_106 p h))
  have linear_recurrence_eq_lem_372 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (polynomial_rings_ne_zero_lem_20 (n0 _ h.1.1) (convexMeasureDef_106 p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := matrix_linear_prop_of_sum_lem_110 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => submoduleDef_184 (𝒟.θ p.2.1) (submoduleDef_184 (θ p.1.2) (θ p.2.2))) linear_recurrence_eq_lem_486
      (polynomial_rings_prop_lem_32 c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [submoduleDef_184, CoreArithmeticNs3622.artin_galois_exists_lem_240]; ring)
    have c2 := matrix_linear_prop_of_sum_lem_110 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => submoduleDef_184 (co M p.1.1) (submoduleDef_184 (θ p.1.2) (θ p.2.2))) linear_recurrence_eq_lem_500
      (polynomial_rings_prop_lem_32 c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [submoduleDef_184]; ring)
    have matrix_linear_eq_lem_12938 := polynomial_rings_eq_lem_1200 x combinatorics_graph_eq_lem_5482 abelian_heights_eq_lem_2914 b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => submoduleDef_184 (co M p.1.1) (co M p.2.1)) linear_recurrence_eq_lem_320
      (polynomial_rings_prop_lem_32 c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [submoduleDef_184]; ring)
    refine finrank_exists_of_card_abs_lem a.l a.b.hB1 h_step_hyp_214 (fun p : B.P r × B.P r => zmodDef_96 p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (tendstoDef_18 e p.1.2 p.2.2)) (fun p h => ⟨(matrix_linear_ne_zero_lem_760 p h).1, polynomial_rings_le_lem_1756 p h⟩)
      (fun p h T t => ?_) (finrank_det_le_of_submodule_matrix_lem (φ := fun p : B.P r × B.P r => submoduleDef_184 (co M p.1.1) (co M p.2.1))
        (polynomial_rings_prop_lem_32 matrix_linear_eq_lem_12938 Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨polynomial_rings_le_lem_1608 p h, polynomial_rings_le_lem_1756 p h, ?_⟩)
    · have m := (linear_recurrence_iff_lem_94.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (matrix_linear_iff_lem_798 a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := polynomial_rings_mem_lem_270 (polynomial_rings_mem_lem_270 (sp _ m.1.1 _ u) (polynomial_rings_dvd_lem_56 (θ p.1.2))) (polynomial_rings_mem_lem_270 (sp _ m.2.1 _ u') (polynomial_rings_dvd_lem_56 (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), polynomial_rings_mem_lem_384 c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (coreArithmeticDef_2492.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (coreArithmeticDef_2492.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := mvpoly_poly_ideal_mem_lem_34 k.1 (none, u') (.inr rfl)
      obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := mvpoly_poly_ideal_mem_lem_34 (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, submoduleDef_184]; ring⟩
  · have s := (linear_recurrence_iff_lem_94.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p.1.1, ∀ Z' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (matrix_linear_iff_lem_798 a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := polynomial_rings_mem_lem_270 (h_mem_hyp_3906 (zmodDef_96 p.1.1 p.2.1) (matrix_linear_ne_zero_lem_760 p (s h)).1 _ t) (polynomial_rings_dvd_lem_56 (Θ (card_abs_prod_le_lem e p.1.2 p.2.2)))
      polynomial_rings_mem_lem_384 c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := matrix_linear_prop_of_sum_lem_110 h_step_hyp_214 (fun p : B.P r × B.P r => zmodDef_96 p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (tendstoDef_18 e p.1.2 p.2.2)) (fun p h => ⟨polynomial_rings_le_lem_1608 p h, polynomial_rings_le_lem_1756 p h⟩) c
    have c2 := polynomial_rings_prop_lem_1522 x combinatorics_graph_eq_lem_5482 abelian_heights_eq_lem_2914 b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => submoduleDef_184 (co M p.1.1) (co M p.2.1)) linear_recurrence_eq_lem_320
      (core_arithmetic_eq_lem_22754 c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [submoduleDef_184, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have matrix_linear_eq_lem_12938 := finrank_exists_of_card_abs_lem a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => submoduleDef_184 (co M p.2.1) (submoduleDef_184 (θ p.1.2) (θ p.2.2))) linear_recurrence_eq_lem_844
      (fun p h T t => ⟨_, st p h T t _ (OptimalSubvarieties.matrix_linear_mem_lem_1500 _ (s h).2.1), rfl, rfl⟩)
      (polynomial_rings_prop_lem_32 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [submoduleDef_184]; ring)
    have combinatoricsGraphDef_634 := finrank_exists_of_card_abs_lem a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => submoduleDef_184 (𝒟.θ p.1.1) (submoduleDef_184 (θ p.1.2) (θ p.2.2))) linear_recurrence_eq_lem_372
      (fun p h T t => ⟨_, st p h _ (OptimalSubvarieties.matrix_linear_mem_lem_1500 _ (s h).1.1) T t, rfl, rfl⟩)
      (polynomial_rings_prop_lem_32 matrix_linear_eq_lem_12938 (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [submoduleDef_184]; ring)
    exact polynomial_rings_prop_lem_32 combinatoricsGraphDef_634 (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [submoduleDef_184, CoreArithmeticNs3622.artin_galois_exists_lem_240]; ring
end MixedShimura.T
