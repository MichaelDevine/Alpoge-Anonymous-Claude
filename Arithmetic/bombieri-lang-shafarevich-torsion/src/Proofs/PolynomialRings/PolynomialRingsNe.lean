import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.MatrixLinear.MatrixLinearNs250MvpolyPolySubmodule
set_option autoImplicit false

open CanonicalHeights.P.MatrixLinearNs250 MvPolynomial in
theorem CanonicalHeights.P.polynomial_rings_ne_zero_lem_28 : CanonicalHeights.MatrixStruct44 := by
  intro G I I' _ _ _ y z s ρ ne inj reg absDef_436
  have p1 : ∀ {J : Type} (c : CanonicalHeights.Q) (x : J → CanonicalHeights.Q), c ≠ 0 → CanonicalHeights.ConvexMeasureNs1122 (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : PolynomialRingsNs712 y z := fun b c η c0 val_fld_3528 m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η val_fld_3528).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, h_finrank_le_hyp_128, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero h_finrank_le_hyp_128 (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ h_finrank_le_hyp_128⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, CanonicalHeights.core_arithmetic_eq_lem_154 y S ⊆ CanonicalHeights.core_arithmetic_eq_lem_154 (fun a => CanonicalHeights.sum_iff_lem_44 (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (sum_eq_lem_20 (b := b) (g.matrix_linear_eq_lem_120 ρ absDef_436) (g.absDef_436 s) (fun a => (ne _).2) s0 (MatrixLinearNs332.absDef_436 (cone_2 m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (sum_eq_lem_20 g g (fun a => (ne a).2) (fun a => (ne a).2) (cone_2 m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ CanonicalHeights.core_arithmetic_eq_lem_154 y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((mvpoly_poly_card_exists_lem_10 p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact matrix_linear_eq_of_matrix_lem_4 (ne _).2 (s0 b) (matrix_linear_prop_of_mvpoly_poly_lem_16 (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
