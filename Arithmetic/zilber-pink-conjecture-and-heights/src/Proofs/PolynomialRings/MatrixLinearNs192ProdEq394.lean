import Proofs.PolynomialRings.MatrixLinearNs192PolynomialRings872

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] OptimalSubvarieties.co CoreArithmeticNs1418.E
variable (tac_step_4 : CoreArithmeticNs2920) (matrixLinearDef_936 : F.MvpolyPolyIdealStruct104) (p1 : CurveReduction.PolynomialRingsNs244) {j M M' R v : ℕ} (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R) (hM : 0 < M') (coreArithmeticDef_2492 : DetStruct g r M' (IsCoreArithmeticIffPred24 g M'))
  (eq : MatrixLinearNs2038 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → tensorLiouvilleDef_74 (g * j) (r * j) M' → tensorLiouvilleDef_74 g r M'}
  (hπ : ∀ p : Fin j → ArtinGaloisNs1088 (g + r), (∀ i, p i ∈ absDef_574 g r) →
    matrixLinearDef_486 j p ∈ absDef_574 (g * j) (r * j) ∧ ∀ k, co M' (matrixLinearDef_486 j p) k = ∏ i, co M' (p i) (π i k))
  {ι : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : tensorLiouvilleDef_74 g r M} {I : Fin v → tensorLiouvilleDef_74 g r M}
include hπ in
theorem prod_eq_lem_394 {p : Fin j → ArtinGaloisNs1088 (g + r)} {c : tensorLiouvilleDef_74 g r M'} (hp : ∀ i, p i ∈ absDef_574 g r ∧ co M' (p i) c ≠ 0) :
    co M' (matrixLinearDef_486 j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.linear_recurrence_le_lem (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem card_le_of_mvpoly_poly_lem_14 (p1 : CurveReduction.PolynomialRingsNs244) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : MatrixLinearNs1270 f Z (2 ^ Z)) : MatrixLinearNs2108 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include tac_step_4 matrixLinearDef_936 p1 h_le_hyp_9428 hM coreArithmeticDef_2492 eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (ArtinGaloisNs1088 (g + r))} {W : Set (ArtinGaloisNs1088 (g * j + r * j))} (coreArithmeticDef_800 : PolynomialRingsNs2300 (absDef_574 g r) (co M) Set.univ δ V)
    (coreArithmeticDef_1054 : PolynomialRingsNs2300 (absDef_574 (g * j) (r * j)) (co M') Set.univ δ W) (mvpoly_poly_eq_lem_1986 : δ + 1 ≤ R₀) (polynomial_rings_eq_lem_4406 : (δ + 1) ^ Fintype.card (tensorLiouvilleDef_74 g r M) ≤ R₀)
    (polynomial_rings_eq_lem_3516 : (δ + 1) ^ Fintype.card (tensorLiouvilleDef_74 (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (tensorLiouvilleDef_74 g r M') + 1 ≤ R) (matrix_linear_eq_lem_12938 : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (matrix_linear_eq_lem_8260 : ∀ p : Fin j → ArtinGaloisNs1088 (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → matrixLinearDef_486 j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.linear_recurrence_le_lem (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (ArtinGaloisNs40 ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → ArtinGaloisNs1088 (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → matrixLinearDef_486 j p ∈ W → Φ (fun x : Fin j × Fin v => F.linear_recurrence_le_lem (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have IsMvpolyPolyCoeffNeZeroPred : ∀ T k, F.linear_recurrence_le_lem (co M) c₀ T k = F.linear_recurrence_le_lem (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.linear_recurrence_le_lem, hι]
  have sV : V ⊆ absDef_574 g r := by obtain ⟨_, -, rfl⟩ := coreArithmeticDef_800; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := mvpoly_poly_iff_of_card_lem_2 coreArithmeticDef_800 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨μ', h_step_hyp_12540, n', e', a', 𝒢', matrix_linear_exists_lem_712, h_eq_hyp_9582⟩ := mvpoly_poly_iff_of_card_lem_2 coreArithmeticDef_1054 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := mvpoly_poly_card_le_lem_40 ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩ := mvpoly_poly_tot_deg_mem_lem (d := E 2 R)
    (s.filter fun f => MatrixLinearNs2108 (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert artin_galois_eq_of_mvpoly_poly_lem_404 (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ absDef_574 g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have MatrixLinearNs1918 : R₀ ≤ R := le_trans (by nlinarith) matrix_linear_eq_lem_12938
  have pr : ∀ {q : Fin j → ArtinGaloisNs1088 (g + r)}, (∀ i, q i ∈ absDef_574 g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      ConvexMeasureNs1122 (co M' (matrixLinearDef_486 j q)) fun k => ∏ i, F.linear_recurrence_le_lem (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [prod_eq_lem_394 hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases mvpoly_poly_log_height_le_lem_8 tac_step_4 matrixLinearDef_936 h_le_hyp_9428 hM coreArithmeticDef_2492 eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.linear_recurrence_le_lem (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (card_le_of_mvpoly_poly_lem_14 p1 f1), card_le_of_mvpoly_poly_lem_14 p1 f1, linear_recurrence_eq_lem_228⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (matrix_linear_eq_lem_8260 p' (fun i => ⟨(g2 _ (h2 i).1 _ (mvpoly_poly_iff_lem_160 _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((h_eq_hyp_9582 _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (SmoothHypersurfaces.core_arithmetic_prop_lem_12 ((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inl (Sum.inr x))).mono (by omega))
      ((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [matrix_linear_le_lem_32, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (IsMvpolyPolyCoeffNeZeroPred _ _)))).trans (IsMvpolyPolyCoeffNeZeroPred _ _).symm
  · have := (g2 _ (hp' i).1 _ (mvpoly_poly_iff_lem_160 _ (hp i).2)).1 (hp i).1 F hF
    simp only [IsMvpolyPolyCoeffNeZeroPred] at this ⊢
    have key := h3 _ (SmoothHypersurfaces.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact ArtinGaloisNs1654.polynomialRingsDef_42 _) (by omega) MatrixLinearNs1918)
    simp only [matrix_linear_le_lem_32, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (SmoothHypersurfaces.comp (d := j + 1) (matrix_linear_exists_lem_712 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(ArtinGaloisNs1654.polynomialRingsDef_42 _).mono (by omega), (ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem _ fun _ => ArtinGaloisNs1654.polynomialRingsDef_42 _).mono (by simp)]) matrix_linear_eq_lem_12938 MatrixLinearNs1918)
    simp only [matrix_linear_le_lem_32, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((h_eq_hyp_9582 _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end OptimalSubvarieties.MatrixLinearNs192
