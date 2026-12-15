import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem matrix_linear_eq_lem_4774 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (ju : IsMatrixLinearExistsPred444) (idealSubmoduleDef : IsComplexAnalyticEqPred252) : IsCardExistsPred34 := fun g =>
    ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (b.val_fld_5582 g)) (ju g)) (idealSubmoduleDef g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, idealSubmoduleDef⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.val_fld_284 g₁).choose_spec.2 _ (b.val_fld_284 g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := coreArithmeticDef_2492.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.val_fld_2866 g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, artinGaloisDef_260⟩ := matrix_linear_iff_lem_658 G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : ArtinGaloisNs1088 (g₁ + g + (r₁ + r))), finrankSubmoduleDef_2 U T < B ∧ finrankSubmoduleDef_8 U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have val_fld_2604 : ∀ γ : Γ.filter MatrixLinearNs1276, MatrixLinearNs1276 γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z IsConvexMeasureExistsPred82 using fun (γ : Γ.filter MatrixLinearNs1276) (Z : 𝒮) => matrix_linear_mem_lem_1610 G l coreArithmeticDef_2492 Z.1 (val_fld_2604 γ)
  choose C hC using fun x : (Γ.filter MatrixLinearNs1276 × 𝒮) × Fin B × Fin B => matrix_linear_exists_lem_1288 G l k b M0 hg (ha r 𝔲 D)
    (artin_galois_eq_lem_6510 G b hg D (val_fld_2604 x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S WittSubspaceWeightNs10 h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.val_fld_1226 g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => polynomial_rings_prop_lem_1074 c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, matrix_linear_le_lem_2088⟩ := sum_le_of_card_lem_18 C (fun x p => ∃ q ∈ absDef_574 g r, ConvexMeasureNs1122 (D.θ p) (D.θ q) ∧ arithmeticAction x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).CoreArithmeticNs16 ∧
      IsSubmoduleMatrixAbsLePred (min c c₁) (arithmeticAction x.1.1.1.1 q) ∧ arithmeticAction x.1.1.1.1 q ∈ arithmeticAction x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.matrixLinearDef_510 (D.coreArithmeticDef_62 (arithmeticAction x.1.1.1.1 q)) = n ∧ ∃ 𝔥, ConvexMeasureNs1540 𝔥 (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction x.1.1.1.1 q)) ∧ MatrixLinearNs466 𝔥 ((1 + N₀) * N) ∧
        finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction x.1.1.1.1 q)) = x.2.1 ∧ finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔥 (zmodDef_96 (arithmeticAction γ₁.1 s) T) → T ∈ D.coreArithmeticDef_62 (arithmeticAction x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h1 p hp
    have m := artin_galois_subset_lem_16 hV a1
    obtain ⟨Y, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s1 p m
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, _, -, polynomial_rings_exists_lem_690⟩ := s2 Y p polynomial_rings_eq_lem_4406
    obtain ⟨-, n1, -, polynomial_rings_not_lem_24⟩ := ((l.val_fld_3830 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) p, q ∈ Y.Z :=
      ⟨_, polynomial_rings_not_lem_24.ge ⟨_, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m).1, rfl⟩, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.val_fld_1226 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => polynomial_rings_prop_lem_1074 c0 (min_le_left _ _)) q witt_subspace_eq_lem_336.1
    obtain ⟨γ', coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := (hΓ γ g1).2
    have artin_galois_eq_lem_4184 := polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l artin_galois_eq_lem_1364) witt_subspace_eq_lem_336.1
    have matrix_linear_eq_lem_266 : arithmeticAction γ'.1 (arithmeticAction (γ'⁻¹ * γ).1 q) = arithmeticAction γ.1 q := by
      rw [← core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l artin_galois_eq_lem_1364) artin_galois_eq_lem_10278 witt_subspace_eq_lem_336.1, mul_inv_cancel_left]
    have matrix_linear_eq_lem_11610 := (D.sep p m _ artin_galois_eq_lem_4184).2 ⟨_, artin_galois_eq_lem_1364, q, witt_subspace_eq_lem_336, rfl⟩
    have finrank_eq_lem_10 := IsConvexMeasureExistsPred82 ⟨γ', Finset.mem_filter.2 ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩⟩ ⟨Y, mvpoly_poly_eq_lem_1986⟩ _ artin_galois_eq_lem_1364 q ⟨polynomial_rings_eq_lem_3516 witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩
    rw [mul_inv_cancel_left] at finrank_eq_lem_10
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.coreArithmeticDef_62 (arithmeticAction γ.1 q) = arithmeticAction γ.1 '' D.coreArithmeticDef_62 p := by
      rw [((idealSubmoduleDef r 𝔲 D V hV q witt_subspace_eq_lem_336.1).2 γ g1).2.1, ((idealSubmoduleDef r 𝔲 D V hV p m).1 q witt_subspace_eq_lem_336.1 ((D.sep p m q witt_subspace_eq_lem_336.1).2 (artin_galois_mem_lem_1248 _ witt_subspace_eq_lem_336))).1]
    obtain ⟨h_step_hyp_13098, d1, d2⟩ := artinGaloisDef_260 𝔥 _ N a3 polynomial_rings_le_lem_1128
    obtain ⟨δ, d3, -, core_arithmetic_le_lem_3474⟩ := (l.val_fld_366 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨h_step_hyp_41478, combinatorics_graph_eq_lem_3330⟩ := matrix_linear_exists_lem_996 G δ h_step_hyp_13098
    have matrix_eq_zero_lem_198 := (d2 s hs' q witt_subspace_eq_lem_336.1).2 ⟨p, ((l.val_fld_546 g r _ p n1).2.1 q witt_subspace_eq_lem_336).2.1.ge (matrix_linear_mem_lem_1500 _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩⟩, ⟨Y, mvpoly_poly_eq_lem_1986⟩), ⟨_, (hB (core_arithmetic_le_lem h_step_hyp_41478) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction γ.1 q))).1⟩,
      ⟨_, (hB (core_arithmetic_le_lem h_step_hyp_41478) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction γ.1 q))).2⟩), _, artin_galois_eq_lem_4184, matrix_linear_eq_lem_11610, ?_⟩
    rw [matrix_linear_eq_lem_266, e1]
    refine ⟨finrank_eq_lem_10.1, g2, ⟨⟨_, witt_subspace_mem_lem_272 hV a1 artin_galois_eq_lem_4184 matrix_linear_eq_lem_11610, matrix_linear_eq_lem_266⟩, finrank_eq_lem_10.2⟩, (artin_galois_eq_lem_6510 G b hg D g1 cl).2.2.trans a2, h_step_hyp_41478,
      core_arithmetic_le_lem_3474 s hs' q witt_subspace_eq_lem_336.1 ▸ ((matrix_linear_dvd_lem_14 G l d3 combinatorics_graph_eq_lem_3330).2.2 _ matrix_eq_zero_lem_198.1).2.1 matrix_eq_zero_lem_198, convex_measure_eventually_lem_94 ((matrix_linear_dvd_lem_14 G l d3 combinatorics_graph_eq_lem_3330).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_3084 l g1) hT
    have f2 := matrix_linear_eq_lem_4446 G l (matrix_linear_eq_lem_3084 l g1) hT
    rw [inv_inv] at f2
    have linear_recurrence_eq_lem_228 := ((matrix_linear_dvd_lem_14 G l (matrix_linear_eq_lem_3084 l d3) (artin_galois_eq_lem_822 δ combinatorics_graph_eq_lem_3330)).2.2 _ h.1).2.1 h
    rw [← f2, ← core_arithmetic_le_lem_3474 s hs' _ f1, matrix_linear_eq_lem_4446 G l d3 (((l.val_fld_366 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at linear_recurrence_eq_lem_228
    obtain ⟨T', linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := (d2 s hs' _ f1).1 linear_recurrence_eq_lem_228
    exact ⟨_, witt_subspace_mem_lem_272 cl (polynomial_rings_le_lem_1056 T' linear_recurrence_eq_lem_836.1 linear_recurrence_eq_lem_360) f1 (matrix_linear_eq_lem_3008 ((D.sep _ f1 _ linear_recurrence_eq_lem_836.1).2 (artin_galois_mem_lem_1248 _ linear_recurrence_eq_lem_836))), f2⟩) h3
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 using t2
  obtain ⟨T, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := hC x _ r2 n _ (S'.image fun p => arithmeticAction x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) WittSubspaceWeightNs10)
    (Finset.forall_mem_image.2 core_arithmetic_exists_lem_1208) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := core_arithmetic_exists_lem_182 p hp
        obtain ⟨a', a2, a3⟩ := matrix_linear_eq_lem_3008 (core_arithmetic_exists_lem_182 p' hp')
        rw [← matrix_linear_eq_lem_4446 G l (val_fld_2604 x.1.1) (witt_subspace_eq_lem_336 p' hp'), ← show _ = arithmeticAction _ (q p') from e, matrix_linear_eq_lem_4446 G l (val_fld_2604 x.1.1) (witt_subspace_eq_lem_336 p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((idealSubmoduleDef r 𝔲 D V hV p (artin_galois_subset_lem_16 hV (h1 p (t1 hp)).1)).1 _ (witt_subspace_eq_lem_336 p hp) (core_arithmetic_exists_lem_182 p hp)).2 (((idealSubmoduleDef r 𝔲 D V hV _ (witt_subspace_eq_lem_336 p hp)).2
    _ (val_fld_2604 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (artin_galois_eq_lem_6510 G b hg D (val_fld_2604 x.1.1) hV).1 core_arithmetic_eq_lem_20322 (e ▸ matrix_linear_ne_zero_lem_334 p hp) wittMvpolyPolyDef_84 u4 h_lt_hyp_1872))⟩
end OptimalSubvarieties
