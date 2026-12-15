import Proofs.PolynomialRings.MatrixLinearNs1156MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1156
open Matrix Module PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsAbsExistsPred156)
open PureShimura.L (card_abs_eq_lem_4)
open PureShimura.WittSubspaceNs26 (polynomial_rings_mem_lem_546 matrix_linear_mem_lem_1500 closed_eq_lem_28)

theorem finrank_exists_lem_42 {n : ℕ} {N : ℤ} (A : CoreArithmeticNs1920 n ℤ) {w : IsPolynomialRingsEqPred490 n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem statement_type_bridge (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) {D : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} (ht : D.CoreArithmeticNs236 U y)
    (hn : D.ArtinGaloisNs1668 V x) (s : D.submoduleAbsDef U y ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, V.map (submoduleDef_162 γ).mulVecLin = U ∧ arithmeticAction γ '' D.submoduleAbsDef V x = D.submoduleAbsDef U y := by
  obtain ⟨γ, a, h⟩ := (matrix_linear_le_lem_842 D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 complex_analytic_eq_lem_634 (polynomial_rings_eq_lem_90 a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((val_fld_3346 D U y).2 ht).2.2 _ _ b h) ((artin_galois_eq_lem_5810 γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (closed_eq_lem_28 (h (matrix_linear_mem_lem_1500 ht.1.1)).2).symm⟩

theorem matrix_linear_le_lem_368 (base : IsConvexMeasureEqPred2) (alg : ArtinGaloisStruct436) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (c2 : F.ArtinGaloisNs674) (k : K)
    (m0 : MatrixLinearNs14) (tr : IsMatrixLinearIffPred92) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (polynomial_rings_prop_lem_1164 : PolynomialRingsNs2174) : IsMatrixLinearEqPred1664 := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : MatrixLinearNs1520 D.n}, T.SchemesCurvesNs244 σ a b u → CombinatoricsGraphNs26 u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, matrix_linear_mem_lem_2820⟩ : ∃ U', D.CoreArithmeticNs236 U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.finrankDef_12 U' y' = D.finrankDef_12 U y ∧
      T.IsMatrixLinearExistsPred466 σ u (D.submoduleAbsDef U y) (D.submoduleAbsDef U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := abs_le_of_sum_lem m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := polynomial_rings_prop_lem_1164 D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := polynomial_rings_prop_lem_1164 D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) ⊆ IsAbsExistsPred156 (flip (T.IsMatrixLinearExistsPred124 σ u 3)) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (artin_galois_subset_lem_16 z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := statement_type_bridge val_fld_3346 complex_analytic_eq_lem_634 matrix_linear_le_lem_842 ht t₂.1 (((polynomial_rings_mem_lem_546 _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← polynomial_rings_eq_lem_3604 (S := D.submoduleAbsDef U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, matrix_linear_mem_lem_2820⟩ := combinatoricsGraphDef_634 D T σ y y' u U₁ x₁ _ co m t₁.1 (matrix_linear_mem_lem_1500 ht.1.1) (fun _ => And.left)
      (core_arithmetic_le_lem_6338 D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (polynomial_rings_mem_lem_546 _ _ a)
    obtain ⟨c, e', d, -, t⟩ := complex_analytic_eq_lem_634 D D _ U₁ x₁ ((card_abs_eq_lem_4 D 3).2 δ (polynomial_rings_eq_lem_90 a')) t₁.1
    rw [← WittSubspaceNs26.matrix_linear_eq_lem_8040, e'] at h matrix_linear_mem_lem_2820
    exact ⟨_, ((val_fld_3346 D _ _).2 (t t₁)).1 y' h, (artin_galois_eq_lem_5810 δ U₁).trans (r₁.antisymm (e₀ ▸ (artin_galois_eq_lem_5810 γ U₂).trans_le r₂)),
      ((val_fld_3436 D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), closed_eq_lem_28 h.2 ▸ matrix_linear_mem_lem_2820⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := polynomial_rings_prop_lem_1164 D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := statement_type_bridge val_fld_3346 complex_analytic_eq_lem_634 matrix_linear_le_lem_842 ht t.1 (fun p a => let ⟨q, b, r⟩ := matrix_linear_mem_lem_2820 3 three_pos p a
      s ⟨q, polynomial_rings_mem_lem_546 _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := matrix_linear_mem_lem_2820 N p _ (e.subset ⟨x'', matrix_linear_mem_lem_1500 t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← s2, mulVecLin_apply, mulVec_mulVec, submoduleDef_162, (L.matrix_linear_eq_lem_8980 γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, mvpoly_poly_eq_lem_1986, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (core_arithmetic_dvd_lem_190 (core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (matrix_eq_lem_450 c) artin_galois_eq_lem_6518) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (finrank_exists_lem_42 β.1 polynomial_rings_eq_lem_4406 i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := matrix_linear_mem_lem_2820 1 one_pos x a
  obtain ⟨Y, -, h⟩ := MatrixLinearNs2372.PolynomialRingsNs244.norm_abs_exists_of_card_lem ((matrix_linear_le_lem_842 D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction β⁻¹ '' D.submoduleAbsDef U' y' = Y ∧ arithmeticAction β q ∈ D.submoduleAbsDef U' y' ∧ MatrixLinearNs774 n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 d c) (matrix_eq_lem_450 ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := matrix_linear_mem_lem_2820 n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [WittSubspaceNs26.core_arithmetic_eq_lem_248])
      exact ⟨_, ⟨⟨β⁻¹, polynomial_rings_eq_lem_90 (inv_mem a'), rfl⟩, q, ⟨_, b, core_arithmetic_iff_lem_162 β q⟩, rfl⟩, β, a', rfl, b,
        core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.core_arithmetic_eq_lem_24950, e', polynomial_rings_eq_lem_5726 e], this⟩

end PureShimura.MatrixLinearNs806.MatrixLinearNs1156
