import Proofs.CoreArithmetic.CoreArithmeticNs3312CoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def schemesCurvesDef_258 {G : ℕ} (a n : Fin G) : ArtinGaloisNs1088 G := single a n 1 + single n a 1
theorem combinatorics_graph_exists_lem_12 {G : ℕ} (a n : Fin G) : (schemesCurvesDef_258 a n).IsSymm := by
  rw [schemesCurvesDef_258, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem core_arithmetic_eq_of_matrix_lem_476 {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : MatrixLinearNs1568 g M → MatrixLinearNs1568 g L, ∀ (T : ArtinGaloisNs1088 (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem combinatorics_graph_prop_lem_1018 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) : ∃ γ₀ : IsMultiplicativeSpectrumPoint g, γ₀.1 = artin_galois_mem_lem_1100 γ.1 ∧
    ∀ T ∈ absDef_574 g r, tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T) ∧ arithmeticAction γ₀.1 (tau_2 T) ∈ absDef_314 g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (tau_2 T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : ArtinGaloisNs1088 (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (tau_2 T) a b := by
  obtain ⟨witt_subspace_eq_lem_336, γ₀, -, -, core_arithmetic_exists_lem_182, -⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ hγ
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := (log_sum_prod_exists_lem g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (linear_recurrence_eq_lem_486 _).1 witt_subspace_eq_lem_336
  have h5 : γ' = combinatoricsGraphDef_32 γ₀.1 := by rw [← (linear_recurrence_eq_lem_500 γ' h1 b c).1, ← h3, core_arithmetic_exists_lem_182]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : AbelianHeightsNs14 (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
    have h4 := congrFun (congrFun h3 (matrix_linear_eq_lem_9940 g r (.inr (.inr i)))) (matrix_linear_eq_lem_9940 g r x)
    change γ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inr i))) _ = (1 : AbelianHeightsNs14 (g + r) ℤ) (matrix_linear_eq_lem_9940 g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, core_arithmetic_exists_lem_182, fun T hm => ?_⟩
  have hτ : tau_2 T ∈ absDef_314 g := hm.2
  have d := (((sqrtNormIntegralDef g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(abelian_heights_eq_lem_2914 g r).2.2.1 γ hγ, ← core_arithmetic_exists_lem_182], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hm
    rw [(sqrtNormIntegralDef g).1]
    conv_lhs => rw [(sqrtNormIntegralDef _).1, h3, ← a1, ((abelian_heights_eq_lem_2914 g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [tau_2, IsConvexMeasureExistsPred2]
  · rw [(sqrtNormIntegralDef g).1]
    exact (((sqrtNormIntegralDef g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, core_arithmetic_exists_lem_182, artin_galois_mem_lem_1100, tau_2]

theorem combinatorics_graph_eq_lem_4740 : IsComplexAnalyticEqPred150 := by
  intro sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 core_arithmetic_eq_lem_9840 val_fld_2816 mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 IsMatrixLinearLePred76 h_step_hyp_3256 g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := coreArithmeticDef_2492 g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, matrix_linear_eq_lem_10524, -⟩ := IsMatrixLinearLePred76 g r
  obtain ⟨ι, hι⟩ := core_arithmetic_eq_of_matrix_lem_476 (g := g) (r := r) good.polynomial_rings_prop_lem_952.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ absDef_574 g r, co M T (none, c₀) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀ :=
    fun T hT => (((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.2 M (none, c₀)).2
  have polynomial_rings_prop_lem_664 : ∀ v ∈ MatrixLinearNs1970 g r, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.linear_recurrence_le_lem (co M) (none, c₀) (sym x) κ) v := fun v core_arithmetic_eq_lem_15176 h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (matrix_linear_eq_lem_10524 M κ)).1 v core_arithmetic_eq_lem_15176)
      (((hH _).1 (matrix_linear_eq_lem_10524 M (none, c₀))).1 v core_arithmetic_eq_lem_15176) ((nu _ core_arithmetic_eq_lem_15176).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ artin_galois_eq_lem_4852 g r L, ∀ v ∈ MatrixLinearNs1970 g r, sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) ∧ complexAnalyticDef_36 γ v ∈ MatrixLinearNs1970 g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (arithmeticAction γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (complexAnalyticDef_36 γ v)) κ = s * co M (sym v) κ := fun γ hγ v core_arithmetic_eq_lem_15176 => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := combinatorics_graph_prop_lem_1018 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 p1
    obtain ⟨a1, a2, a3, -⟩ := h _ core_arithmetic_eq_lem_15176
    have e := ((core_arithmetic_eq_lem_9840 _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ core_arithmetic_eq_lem_15176
    refine ⟨e, ⟨core_arithmetic_eq_lem_4058 _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change tau_2 _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v core_arithmetic_eq_lem_15176 h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := combinatorics_graph_prop_lem_1018 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ TensorLiouvilleNs68 (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v core_arithmetic_eq_lem_15176 h0 => ?_⟩
    obtain ⟨a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h _ core_arithmetic_eq_lem_15176
    obtain ⟨s1, s2, s, s0, -, witt_subspace_eq_lem_2272⟩ := st γ hγ v core_arithmetic_eq_lem_15176
    have n0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym (complexAnalyticDef_36 γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, witt_subspace_eq_lem_2272, nu _ core_arithmetic_eq_lem_15176]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (mvpolyPolySuppDef_10 (tau_2 (sym v))) = tau_2 (sym v) := matrix_eq_lem_2478 core_arithmetic_eq_lem_15176.2.1
        have t2 := congrFun ((h_step_hyp_3256 g M hM h2).2 γ₀ ε e1 e2 (mvpolyPolySuppDef_10 (tau_2 (sym v))) (by
          change sym _ ∈ absDef_314 g
          rw [t1]; exact core_arithmetic_eq_lem_15176.2) c₀ (y b)) a
        rw [((core_arithmetic_eq_lem_9840 _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [ArtinGaloisNs1126, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, polynomial_rings_exists_lem_148, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [polynomial_rings_le_lem_1056]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_right, matrix_linear_eq_lem_9940 i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : tensorLiouvilleDef_74 g r M) = κ
      have t1 : (fun x => F.linear_recurrence_le_lem (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.linear_recurrence_le_lem (co M) (none, c₀) (sym x) κ) ∘ complexAnalyticDef_36 γ :=
        (op.eventually_mem core_arithmetic_eq_lem_15176).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, witt_subspace_eq_lem_2272⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.linear_recurrence_le_lem, witt_subspace_eq_lem_2272, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • mvpolyPolySuppDef_10 (schemesCurvesDef_258 x (Fin.natAdd g i)) =
          mvpolyPolySuppDef_10 ((den γ.1 (sym v))ᵀ * schemesCurvesDef_258 a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at polynomial_rings_le_lem_1056
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, mvpolyPolySuppDef_10, schemesCurvesDef_258, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [polynomial_rings_le_lem_1056, Pi.single_apply, Matrix.one_apply, eq_comm]
      have matrix_linear_le_lem_2088 := val_fld_2816 _ γ v (mvpolyPolySuppDef_10 ((den γ.1 (sym v))ᵀ * schemesCurvesDef_258 a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [matrix_eq_lem_2478 (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (combinatorics_graph_exists_lem_12 _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at matrix_linear_le_lem_2088
      have matrix_linear_lt_lem_352 := congrArg (fderiv ℂ (fun x => F.linear_recurrence_le_lem (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at matrix_linear_lt_lem_352
      refine Eq.trans ?_ matrix_linear_lt_lem_352.symm
      rw [t1.fderiv_eq, fderiv_comp v (polynomial_rings_prop_lem_664 _ s2 n0 κ) ((core_arithmetic_eq_lem_9840 _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← core_arithmetic_eq_lem_766 (fderiv ℂ (complexAnalyticDef_36 γ) v _), matrix_linear_le_lem_2088]
      rfl
  · have t1 : ∀ i' i : Fin r, ArtinGaloisNs1126 M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.linear_recurrence_le_lem (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (schemesCurvesDef_258 i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.linear_recurrence_le_lem (co M) (none, c₀) (sym (v + t • mvpolyPolySuppDef_10 (schemesCurvesDef_258 (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.linear_recurrence_le_lem (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (schemesCurvesDef_258 i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, polynomial_rings_le_lem_1128⟩ := (abelian_heights_eq_lem_2914 g r).1 _ core_arithmetic_eq_lem_15176
        have polynomial_rings_le_lem_1056 : t • schemesCurvesDef_258 (Fin.natAdd g i') (Fin.natAdd g i) = IsMatrixCoeffMatrixEqZeroPred g (t • schemesCurvesDef_258 i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [IsMatrixCoeffMatrixEqZeroPred, schemesCurvesDef_258, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 (sym v)) core_arithmetic_eq_lem_15176.2 (polynomial_rings_eq_lem_2610 (sym v)) _ (a2.add ((combinatorics_graph_exists_lem_12 i' i).smul t))
        have abs_ne_zero_lem_124 : (fun j => (suppCoeffDef (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [suppCoeffDef, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [core_arithmetic_le_lem_4088, matrix_eq_lem_2478 (combinatorics_graph_exists_lem_12 _ _), polynomial_rings_le_lem_1056, polynomial_rings_le_lem_1128, F.linear_recurrence_le_lem, F.linear_recurrence_le_lem, nu _ c1, nu _ core_arithmetic_eq_lem_15176, (((mvpoly_poly_eq_lem_1986 g r).1 _ c1).2.2.2 M _).1,
          (((mvpoly_poly_eq_lem_1986 g r).1 _ core_arithmetic_eq_lem_15176).2.2.2 M _).1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, abs_ne_zero_lem_124, ex, ex, div_mul_eq_mul_div _ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M _ _), mul_assoc (convex_measure_eq_lem_120 _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (polynomial_rings_prop_lem_664 v core_arithmetic_eq_lem_15176 h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (mvpolyPolySuppDef_10 (schemesCurvesDef_258 (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (schemesCurvesDef_258 i' i i i / 2))).cexp).const_mul
        (F.linear_recurrence_le_lem (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (ArtinGaloisNs1126 M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) c₀)⁻¹ • of fun j a => sumDef_598 (tau_2 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((ArtinGaloisNs1126 M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.linear_recurrence_le_lem (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [ArtinGaloisNs1126, div_eq_inv_mul]
      · rfl
      · simp [ArtinGaloisNs1126]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, schemesCurvesDef_258]
        · simp [e, schemesCurvesDef_258]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ core_arithmetic_eq_lem_15176])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (MatrixLinearNs1568 g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := matrix_linear_ne_zero_lem_38 _ core_arithmetic_eq_lem_15176
    obtain ⟨-, s2, s, -, s1, witt_subspace_eq_lem_2272⟩ := st γ hγ v core_arithmetic_eq_lem_15176
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (MatrixLinearNs1568 g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (polynomialRingsDef_754 (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, matrix_linear_mem_lem_1776, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (MatrixLinearNs1568 g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (MatrixLinearNs1568 g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ core_arithmetic_eq_lem_15176, witt_subspace_eq_lem_2272, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← matrix_linear_mem_lem_616, pow_mul' s₀,
      pow_right_comm]

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
