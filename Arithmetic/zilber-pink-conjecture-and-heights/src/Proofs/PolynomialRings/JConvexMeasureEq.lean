import Proofs.PolynomialRings.JTendstoExistsMono

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Matrix Metric MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142)
open OptimalSubvarieties (subsetEqualIndicator MatrixLinearNs1276 ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264 artin_galois_eq_zero_of_mvpoly_poly_lem_26)
open OptimalSubvarieties.N (artin_galois_subset_lem_16 witt_subspace_mem_lem_272 matrix_linear_eq_lem_3008 mvpoly_poly_eq_lem_74)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {κ κ' S : Type} (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (h3 : 3 ∣ M)
include a x₀ poly_exists_lem_24 l1 h3

theorem convex_measure_eq_lem_120 (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {l : B.L r} {z : B.P r} (n : ArtinGaloisNs1668 l z) (s : submoduleAbsDef l z ⊆ coreArithmeticDef_62 M 𝔲 z) :
    submoduleAbsDef l z ⊆ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, matrix_linear_eq_lem_12938, -, combinatoricsGraphDef_634, combinatoricsGraphDef_290, -⟩, -⟩ := sqrtNormIntegralDef g r B l z n
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := ((l1 g r B).2 _ _).2 n
  have := mvpoly_poly_card_le_lem_4 (B := B) (r := r)
  have t := fun (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n) (h : MatrixLinearNs1276 γ.1 ∧ γ.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3) => artin_galois_mem_lem_78 poly_exists_lem_24 l1 IsMatrixSumEqPred2 h.1 h.2 (polynomial_rings_not_lem_24 n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := core_arithmetic_le_lem_1308 g r B _ Ω Φ ((fun γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n => matrix_linear_eq_lem_120 γ.1 γ.2 '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 z) z) ''
    {γ | MatrixLinearNs1276 γ.1 ∧ γ.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3}) c1 (c2.isConnected ⟨0, matrix_linear_eq_lem_12938⟩) combinatoricsGraphDef_290 (combinatoricsGraphDef_634.le.trans polynomial_rings_not_lem_24) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, matrix_linear_eq_lem_12938, Filter.eventually_of_mem (c1.mem_nhds matrix_linear_eq_lem_12938) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (combinatoricsGraphDef_634.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u, core_arithmetic_le_lem_6248 x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (combinatoricsGraphDef_634.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (statement_type_bridge a l1 IsMatrixSumEqPred2 (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : OptimalSubvarieties.CoreArithmeticNs3170 g M c₀ 𝒯) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (mvpolyPolyDef_182 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (Θ x) (Θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) x))
    (core_arithmetic_eq_lem_10620 : ∀ p ∈ B.X r, dim (B.X r) (polynomial_rings_iff_lem_218 Θ) (coreArithmeticDef_62 M 𝔲 p) + Module.finrank ℚ 𝔲 = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p)
    (cl : ∀ W, Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) W → Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) W)
    (co : ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs262 (B.X r) (polynomial_rings_iff_lem_218 Θ) fun x z => x ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ x)
    (ju : ∀ V (Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲) (x : ℂ → B.P r), Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) V → ArtinGaloisNs2220 x → (x 0).1 ∈ Z.CoreArithmeticNs16 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, ArtinGaloisNs1668 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) →
        IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 (x 0)) (x 0)) fun t => diff_deriv_eq_lem (x t)) → CoreArithmeticNs78 (B.X r) Θ (coreArithmeticDef_62 M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ConvexMeasureNs1340 PP c (matrix_linear_eq_lem_120 γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : CoreArithmeticNs816 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (polynomial_rings_iff_lem_218 Θ) (coreArithmeticDef_62 M 𝔲 p) = k ∧
      ∀ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p, ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, Q s ((N + 2) ^ (e + 1)) (matrix_linear_eq_lem_120 γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, CoreArithmeticNs78 (B.X r) Θ (coreArithmeticDef_62 M 𝔲) V p := by
  classical
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c₀ 𝒯 hg
  have tr : ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ W, Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) W → Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) (matrix_linear_eq_lem_120 γ δ '' W) ∧
      (Subvariety (B.X r) (polynomial_rings_iff_lem_218 Θ) W → Subvariety (B.X r) (polynomial_rings_iff_lem_218 Θ) (matrix_linear_eq_lem_120 γ δ '' W)) ∧
        dim (B.X r) (polynomial_rings_iff_lem_218 Θ) (matrix_linear_eq_lem_120 γ δ '' W) = dim (B.X r) (polynomial_rings_iff_lem_218 Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.val_fld_874 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show IsAbsExistsPred156 (fun x z => x ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ x) W = matrix_linear_eq_lem_120 γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (artin_galois_subset_lem_16 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => artin_galois_mem_lem_78 (γ := γ) (δ := δ) (x := x) (B := B) poly_exists_lem_24 l1 D.symm i d h
  obtain ⟨Γ, hΓ⟩ := coreArithmeticDef_2492.fin
  obtain ⟨T, t1, t2⟩ := abelian_heights_eq_lem_8 (core_arithmetic_le_lem_6248 x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.val_fld_2866 g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n) × OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ MatrixLinearNs1276 i.1.1 ∧ i.1.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z IsConvexMeasureExistsPred82 using fun i : J => OptimalSubvarieties.N.matrix_linear_mem_lem_1610 a.G a.l coreArithmeticDef_2492 i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => OptimalSubvarieties.N.mvpoly_poly_exists_lem_152 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) {z ∈ matrix_linear_eq_lem_120 i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F MatrixLinearNs1718 h_step_hyp_23068 h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := OptimalSubvarieties.N.sum_le_of_card_lem_18 (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      ConvexMeasureNs1122 (Θ p) (Θ q) ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 q) q = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p ∧ (matrix_linear_eq_lem_120 i.1.1.1 i.1.1.2 q).1 ∈ (Z i).CoreArithmeticNs16 ∩ (Z i).Z ∧
        ConvexMeasureNs1340 PP c (matrix_linear_eq_lem_120 i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (matrix_linear_eq_lem_120 i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := artin_galois_subset_lem_16 hV a1
    obtain ⟨W, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s1 _ m.1
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, _, -, polynomial_rings_exists_lem_690⟩ := s2 W _ polynomial_rings_eq_lem_4406
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.val_fld_3830 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => MatrixLinearNs806.card_abs_prod_le_lem B.e (B.π τ) p.2)
        (by ext i j; simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred])) (WittSubspaceNs26.matrix_linear_mem_lem_1500 (matrix_linear_mem_lem_328 m))⟩, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m.1).2⟩
    obtain ⟨matrix_linear_mem_lem_616, -, polynomialRingsDef_754⟩ := core_arithmetic_prop_lem_1610 a l1 D.symm m matrix_linear_mem_lem_1776
    obtain ⟨γ, g1, δ, g2, coreArithmeticDef_2204⟩ := red z matrix_linear_mem_lem_616
    obtain ⟨⟨γ', artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184⟩, δ', matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩ := mm _ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l artin_galois_eq_lem_4184) _ (core_arithmetic_le_lem_6248 x₀.lv _ h3 finrank_eq_lem_10) z matrix_linear_mem_lem_616
    have matrix_linear_ne_zero_lem_334 := IsConvexMeasureExistsPred82 ⟨((γ', δ'), W), ⟨⟨artin_galois_eq_lem_10278, matrix_linear_eq_lem_266⟩, mvpoly_poly_eq_lem_1986⟩, artin_galois_eq_lem_1364, matrix_linear_eq_lem_11610⟩ _ artin_galois_eq_lem_4184 _ ⟨polynomial_rings_eq_lem_3516 matrix_linear_mem_lem_1776.1, matrix_linear_ne_zero_lem_38⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨artin_galois_eq_lem_10278, matrix_linear_eq_lem_266⟩, mvpoly_poly_eq_lem_1986⟩, artin_galois_eq_lem_1364, matrix_linear_eq_lem_11610⟩, _, witt_subspace_eq_lem_336, (mvpolyPolyDef_182 p m _ witt_subspace_eq_lem_336).2 ⟨_, artin_galois_eq_lem_4184, _, finrank_eq_lem_10, z, matrix_linear_mem_lem_1776, rfl⟩, core_arithmetic_exists_lem_182.trans polynomialRingsDef_754, ?_⟩
    rw [← submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l artin_galois_eq_lem_4184) artin_galois_eq_lem_1364 _ _ matrix_linear_mem_lem_616]
    refine ⟨matrix_linear_ne_zero_lem_334, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨coreArithmeticDef_2204, a3 z matrix_linear_mem_lem_1776 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902 using core_arithmetic_eq_lem_20322
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := i.2.2
  have coreArithmeticDef_584 := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, matrix_linear_le_lem_1238⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => matrix_linear_eq_lem_120 i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨polynomial_rings_eq_lem_2634 p m, fun P o => (f1 i P o).2 _ ⟨⟨_, witt_subspace_mem_lem_272 hV (coreArithmeticDef_584 p m).1 (witt_subspace_eq_lem_336 p m) (core_arithmetic_exists_lem_182 p m), rfl⟩, (core_arithmetic_exists_lem_1208 p m).2⟩,
      by rw [(mm _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 _ (witt_subspace_eq_lem_336 p m)).2.2, matrix_linear_ne_zero_lem_334 p m, ← core_arithmetic_eq_lem_10620 p (artin_galois_subset_lem_16 hV (coreArithmeticDef_584 p m).1), (coreArithmeticDef_584 p m).2.1], core_arithmetic_eq_lem_8902 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := core_arithmetic_exists_lem_182 p hp
        obtain ⟨b', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_lem_3008 (core_arithmetic_exists_lem_182 p' hp')
        rw [← norm_exists_lem_180 a core_arithmetic_le_lem_4728 i.1.1.2 (witt_subspace_eq_lem_336 p' hp'), ← show _ = matrix_linear_eq_lem_120 _ _ (q p') from e, norm_exists_lem_180 a core_arithmetic_le_lem_4728 _ (witt_subspace_eq_lem_336 p hp), mvpoly_poly_eq_lem_1986, smul_smul] at polynomial_rings_eq_lem_3516
        exact ⟨_, mul_ne_zero polynomial_rings_eq_lem_4406 matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_3516⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 V hV).1
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (core_arithmetic_exists_lem_1208 p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := matrix_linear_mem_lem_678 v1 t o
    obtain ⟨𝓕, core_arithmetic_le_lem_1694, y2⟩ := cl _ c1
    obtain ⟨j, h_val_hyp_172⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, IsWittSubspaceLtPred50, -, rfl⟩ := core_arithmetic_le_lem_1694 hf
      exact k P n IsWittSubspaceLtPred50 fun T hT => (y2.le hT.1).2 _ hf
    have IsWittSubspaceLtPred50 := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have h_eventually_hyp_96 : ∀ z : B.P r, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z ∘ (·, j) = θ z.2 j • OptimalSubvarieties.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (IsWittSubspaceLtPred50.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, h_eventually_hyp_96, artin_galois_eq_zero_of_mvpoly_poly_lem_26 IsWittSubspaceLtPred50, map_sub, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, h_eventually_hyp_96, artin_galois_eq_zero_of_mvpoly_poly_lem_26 IsWittSubspaceLtPred50, map_sub, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_val_hyp_172))) matrix_linear_le_lem_1238
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tr _ (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_le_lem_4728) _ (inv_mem core_arithmetic_le_lem_2850) W abelianHeightsDef_260.1
  have pm := artin_galois_subset_lem_16 hV (coreArithmeticDef_584 p m).1
  refine ⟨p, u1 m, _, mvpoly_poly_eq_lem_1986 abelianHeightsDef_260, witt_subspace_mem_lem_272 (mvpoly_poly_eq_lem_1986 abelianHeightsDef_260).1 ⟨_, complexAnalyticDef_38, e0 ▸ norm_exists_lem_180 a core_arithmetic_le_lem_4728 _ (witt_subspace_eq_lem_336 p m)⟩ pm (matrix_linear_eq_lem_3008 (core_arithmetic_exists_lem_182 p m)),
    Set.image_subset_iff.2 fun z o => (complexAnalyticDef_128 o).elim fun z' h => ?_, complexAnalyticDef_66.trans polynomial_rings_eq_lem_4406.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, norm_exists_lem_180 a core_arithmetic_le_lem_4728 _ (artin_galois_subset_lem_16 hV h.1)]
    exact h.1
  · obtain ⟨polynomial_rings_eq_lem_3516, -, polynomial_rings_exists_lem_690⟩ := mm _ (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_le_lem_4728) _ (inv_mem core_arithmetic_le_lem_2850) z (artin_galois_subset_lem_16 abelianHeightsDef_260.1 o)
    have core_arithmetic_le_lem_4402 := (mm _ core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 _ (witt_subspace_eq_lem_336 p m)).2.2
    rw [e0] at core_arithmetic_le_lem_4402
    have := And.intro (And.intro (core_arithmetic_eq_lem_10620 _ polynomial_rings_eq_lem_3516) (core_arithmetic_eq_lem_10620 z (artin_galois_subset_lem_16 abelianHeightsDef_260.1 o))) (And.intro (And.intro (core_arithmetic_eq_lem_10620 p pm) (core_arithmetic_eq_lem_10620 _ (artin_galois_subset_lem_16 abelianHeightsDef_260.1 complexAnalyticDef_38)))
      (And.intro (h_le_hyp_11112 z o) (matrix_linear_ne_zero_lem_334 p m)))
    omega
omit poly_exists_lem_24 l1 h3

theorem matrix_linear_eq_lem_4774 (y₀ : CoreArithmeticStruct132) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (matrix_linear_eq_lem_1456 : IsCoreArithmeticExistsPred430) (matrix_linear_eq_lem_976 : IsCoreArithmeticExistsPred226) : IsPolynomialRingsEqPred1028 := fun am poly_exists_lem_24 _ l1 core_arithmetic_le_lem_1308 mvpolyPolyDef_182 core_arithmetic_eq_lem_23704 al two ju cn => by
  have key : ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∀ r 𝔲 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲), 3 ∣ M → ∀ (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (al g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (core_arithmetic_eq_lem_23704 g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨mvpolyPolyDef_182, core_arithmetic_eq_lem_23704⟩, ju⟩ r 𝔲 D h3 B κ _ θ h_step_hyp_59978 hb => show (∀ V (ε : ℝ), Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ θ)) (coreArithmeticDef_62 M 𝔲 p) = k ∧
          OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 ∧ CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s)) → (∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (artin_galois_exists_lem_240 D.θ θ p) (artin_galois_exists_lem_240 D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 D.θ θ) (coreArithmeticDef_62 M 𝔲) V p) ∧ AbelianHeightsNs6 (B.X r) (artin_galois_exists_lem_240 D.θ θ) (coreArithmeticDef_62 M 𝔲) (CoreArithmeticNs2664 M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ConvexMeasureNs1340 PP (min c₀ c₁) (matrix_linear_eq_lem_120 γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.val_fld_1226 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => OptimalSubvarieties.N.polynomial_rings_prop_lem_1074 c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.val_fld_214 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_lem_23704 r 𝔲 D h3 B κ θ h_step_hyp_59978 hb
    have submoduleDef_184 := fun S Q => top (S := S) (Q := Q) a x₀ poly_exists_lem_24 l1 h3 hg D hb.model.ne M0 (mvpolyPolyDef_182 r 𝔲 D h3 B κ θ h_step_hyp_59978 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ h_step_hyp_59978 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((witt_subspace_eq_lem_336 ⊤).1 W).1 h).1) core_arithmetic_exists_lem_182 (ju r 𝔲 D h3 B κ θ h_step_hyp_59978 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := core_arithmetic_le_lem_4974 a l1 D.symm x₀ y₀ poly_exists_lem_24 two q
      refine (submoduleDef_184 _ _ (polynomial_rings_eq_of_abs_lem_16 a x₀ l1 D.symm q y₀ two (a.b.val_fld_5832 g r M _ _ hg) hb fun β _ δ ε hε => abs_exists_lem_314 a x₀ l1 sqrtNormIntegralDef c0 hε matrix_linear_eq_lem_1456 matrix_linear_eq_lem_976 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := hF p m
      exact (nb _ s hs p (artin_galois_subset_lem_16 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, Nat.cast_le.2 (Nat.le_floor v6), h_step_hyp_39770⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, combinatorics_graph_le_lem_2542 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (submoduleDef_184 _ _ (polynomial_rings_exists_of_abs_lem_2 a l1 D.symm fun β _ δ ε hε => matrix_linear_prop_lem_2426 c0 hε matrix_linear_eq_lem_1456 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, matrix_linear_le_lem_1238⟩ := hF p m
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := core_arithmetic_prop_lem_1610 a l1 D.symm (artin_galois_subset_lem_16 hV v) u
    rw [coreArithmeticDef_62, ← matrix_linear_ne_zero_lem_38] at matrix_linear_le_lem_1238
    obtain ⟨γ₀, g1, δ₀, g2, w, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := matrix_linear_le_lem_1238.le (artin_galois_mem_lem_1248 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z matrix_linear_mem_lem_1776).1).1).1)
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w coreArithmeticDef_2204
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((poly_exists_lem_24 g r B).1 γ₀ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l g1) δ₀ (core_arithmetic_le_lem_6248 x₀.lv _ h3 g2)) ((poly_exists_lem_24 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := t' l'
    obtain ⟨matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, -⟩ := t2 w abelianHeightsDef_260
    rw [← show z = matrix_linear_eq_lem_120 γ₀ δ₀ w from artin_galois_eq_lem_10278] at matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684
    obtain ⟨-, t8, t9, -⟩ := matrix_linear_lt_lem_352 z matrix_linear_eq_lem_12402
    refine ⟨l'', t8 (matrix_linear_prop_lem_1706 ((((L _ _).1 v2).2 w).1 coreArithmeticDef_2204)), combinatorics_graph_le_lem_2542 (matrix_linear_le_lem_2088 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (convex_measure_eq_lem_120 a x₀ poly_exists_lem_24 l1 h3 sqrtNormIntegralDef core_arithmetic_le_lem_1308 D.symm matrix_linear_eq_lem_12402 (matrix_linear_eq_lem_1684.ge.trans ?_))).trans (artin_galois_mem_lem_78 poly_exists_lem_24 l1 D.symm i d matrix_linear_mem_lem_1776).2.1.le)⟩
    rintro _ ⟨o, matrix_linear_le_lem_2040, rfl⟩
    exact matrix_linear_le_lem_1238.ge ⟨γ₀, g1, δ₀, g2, o, complexAnalyticDef_38.le matrix_linear_le_lem_2040, rfl⟩
  exact ⟨fun g => ConvexMeasureNs412.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => ConvexMeasureNs412.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end MixedShimura.J
