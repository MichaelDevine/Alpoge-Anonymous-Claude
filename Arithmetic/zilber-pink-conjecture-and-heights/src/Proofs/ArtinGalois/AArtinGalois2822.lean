import Proofs.ArtinGalois.GPrimeExistsPred214

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.A
open Matrix Complex PadicInt
open PolynomialRingsNs1684 (ArtinGaloisNs2550)

theorem artin_galois_prop_lem_2822 (prime_eq_lem_34 : IsMvpolyPolyPrimeLtPred2) (tor : H.IsFinrankNcardAbsLePred8) (artin_galois_lt_lem_126 : TensorLiouvilleNs180.IsLinearRecurrenceExistsPred54) (good : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (polynomial_rings_exists_lem_634 : IsPrimeExistsPred76) (polynomial_rings_eq_lem_6198 : IsMatrixLinearEqPred2020) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (S : WittSubspaceNs1120)
    (cyc : G.IsPrimeExistsPred214 S) (h_step_hyp_10022 : CoreArithmeticNs1734.IsPrimeExistsPred6 S) (con : IsNcardExistsPred28 S) : IsMvpolyPolySumEqPred2 S := fun D IsCoreArithmeticExistsPred526 y k core_arithmetic_prop_lem_2620 r abelianHeightsDef_526 => by
  obtain ⟨g, c, ζ, z, h_step_hyp_10022⟩ := h_step_hyp_10022 D IsCoreArithmeticExistsPred526
  obtain ⟨c', ζ', z', con⟩ := con D IsCoreArithmeticExistsPred526
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D IsCoreArithmeticExistsPred526 g.𝔱 _ ⟨g.matrix_linear_mem_of_mvpoly_poly_lem_134.1, fun b => (g.matrix_linear_mem_of_mvpoly_poly_lem_134.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.matrix_eq_lem_1910, neg_eq_zero])⟩
  have le : D.submoduleDef_14 D.y₀ ≤ g.𝔱 := sInf_le g.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2
  have cm : D.CombinatoricsGraphNs366 D.y₀ := ⟨g.matrix_linear_mem_of_mvpoly_poly_lem_134.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.matrix_linear_mem_of_mvpoly_poly_lem_134.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, artinGaloisDef_710, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, h_step_hyp_62784, h_step_hyp_63072⟩ : ∃ K : Top.CoreArithmeticNs2402, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@h_step_hyp_62784 _) (@h_step_hyp_62784 _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, MatrixLinearNs996, tac_step_4⟩ := (good D (S.C D)).1 k y core_arithmetic_prop_lem_2620
  haveI := core_arithmetic_prop_lem_2620.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := artin_galois_lt_lem_126 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have witt_subspace_eq_lem_2366 : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have sqrtNormIntegralDef : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have core_arithmetic_le_lem_1308 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_step_hyp_10022 p v (by omega) one.1 (fx _ (witt_subspace_eq_lem_2366 _ (.inl rfl)))
  obtain ⟨u, matrixMatrixDef_198, IsMatrixCardIffPred⟩ := polynomial_rings_eq_lem_6198.1 p e.toLoc
  have tensorPower : PolynomialRingsNs922 u e.w := fun x => by rw [matrixMatrixDef_198]; exact e.matrixDetDef_36 x
  have polynomial_rings_eq_lem_3886 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    IsMatrixLinearLePred72 prime_eq_lem_34 u (by omega) (by rw [matrixMatrixDef_198]; exact one.2 a ha)
  have injDef_44 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := polynomial_rings_eq_lem_3886 a ha; exact (u.hj b).1
  obtain ⟨IsMatrixExistsPred86, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_exists_lem_634 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (polynomial_rings_eq_lem_5700 D (S.C D) p IsMatrixExistsPred86 polynomial_rings_eq_lem_2330).1 u y ⟨core_arithmetic_prop_lem_2620.1, injDef_44 _ (l1 core_arithmetic_prop_lem_2620.2.2.1), fun i j => injDef_44 _ (l1 (core_arithmetic_prop_lem_2620.2.2.2 i j))⟩
  obtain ⟨val_fld_6330, t₀, -⟩ := (polynomial_rings_eq_lem_5700 D (S.C D) p IsMatrixExistsPred86 polynomial_rings_eq_lem_2330).1 u _ ⟨h₀.1, injDef_44 _ (sqrtNormIntegralDef h₀.2.2.1), fun i j => injDef_44 _ (sqrtNormIntegralDef (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : CoreArithmeticNs1920 D.n ℤ_[p]), IsPolynomialRingsEqPred1472 σ z → MatrixLinearNs2044 (S.C D) σ D.y₀ D.y₀ a → (matrix_linear_prop_lem_28 a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (matrixMatrixDef_198 ▸ one.mono (h_step_hyp_63072.trans core_arithmetic_le_lem_1308)) σ h z a c m⟩
  have e₀ : val_fld_6330 = (-ε) • I • mvpoly_poly_eq_lem_10 D.y₀ := by
    obtain ⟨-, ρ, mk, IsMvpolyPolyCoeffEventuallyPred, a⟩ := t₀
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_iff_of_submodule_lem_24 h₀.1
    have f := fun σ h => cyc σ h _ _ (artin_galois_eq_lem_6458 σ) (mk σ h)
    have m1 := fun i j => polynomial_rings_eq_lem_3886 _ (core_arithmetic_le_lem_1308 (hK i j).1)
    have log_sum_prod_exists_lem := fun i j => polynomial_rings_eq_lem_3886 _ (core_arithmetic_le_lem_1308 (hK i j).2)
    have abelianHeightsDef_260 := wt polynomial_rings_eq_lem_2330 u IsMvpolyPolyCoeffEventuallyPred _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have complexAnalyticDef_38 := wt polynomial_rings_eq_lem_2330 u IsMvpolyPolyCoeffEventuallyPred _ (-ε) log_sum_prod_exists_lem fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, mul_one]; module
    have complexAnalyticDef_128 := wt polynomial_rings_eq_lem_2330 u IsMvpolyPolyCoeffEventuallyPred (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (log_sum_prod_exists_lem i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, mul_one, one_mul, zpow_zero]; module
    apply L.matrix_inj_exists_lem (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_zero_lem_1314]
    rw [sub_mul, sub_mul, one_mul, abelianHeightsDef_260, complexAnalyticDef_38] at complexAnalyticDef_128
    show _ = _ • I • D.artinGaloisDef_152 D.y₀
    rw [← core_arithmetic_iff_lem_736]; push_cast at complexAnalyticDef_128 ⊢
    linear_combination (norm := module) complexAnalyticDef_128
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w IsMatrixExistsPred86 Q _ y val_fld_6330 θ (by omega) (by rw [matrixMatrixDef_198]; exact one.1) (polynomial_rings_eq_lem_3886 _ (witt_subspace_eq_lem_2366 _ (.inr rfl))) tensorPower polynomial_rings_eq_lem_2330 q ⟨i, ch⟩
      (polynomial_rings_eq_of_inj_lem_26 tensorPower (by rw [matrixMatrixDef_198]; exact tac_step_4 p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, IsMvpolyPolyCoeffEventuallyPred, a⟩ := t
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := CoreArithmeticNs1734.coeff_exists_lem_34 k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact polynomial_rings_eq_lem_2330.loc u {x} ρ Q ⟨mvpoly_poly_exists_of_ideal_prime_lem u x1, IsMvpolyPolyCoeffEventuallyPred.2.1, fun σ h τ h' => IsMvpolyPolyCoeffEventuallyPred.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := IsMvpolyPolyCoeffEventuallyPred.2.2.2 η h; ⟨b, mvpoly_poly_eq_lem_1986, fun σ h => polynomial_rings_eq_lem_4406 σ (s h)⟩⟩
      fun σ h => v σ _ (core_arithmetic_le_lem_5742 σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end PureShimura.ArtinGaloisNs880.A
