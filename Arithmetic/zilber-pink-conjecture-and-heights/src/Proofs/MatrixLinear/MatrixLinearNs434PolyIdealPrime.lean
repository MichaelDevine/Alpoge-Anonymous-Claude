import Proofs.MatrixLinear.MatrixLinearNs434MatrixLinearEventually

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs434
open Matrix PureShimura PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.R
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixMatrixDef_250 matrixMatrixDef_80 PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open CoreArithmeticNs1418 (E Le)
open W (SchemesCurvesNs450 artin_galois_iff_lem_86)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 matrix_eq_lem_1104)

theorem polyIdealPrimeDef (witt_subspace_eq_lem_3180 : MatrixLinearNs2372.IsAbsExistsPred98) (witt_subspace_le_lem_560 : MatrixLinearNs2372.SubmoduleMatrixCardStruct8) : CardStruct106 := fun D g r τ B q N R Λ ⟨b, matrix_linear_le_lem_2338, y, hy, yR⟩ h matrix_linear_exists_lem_470 matrixDef_32 IsMvpolyPolyExistsPred142 matrixDef_730 MatrixLinearNs996 IsSqrtPrimeLePred h_step_hyp_42172 hΛ => by
  have fx : ∀ v, artin_galois_iff_lem_86 (1 : CoreArithmeticNs1920 D.n ℚ) *ᵥ v = v := fun v => by rw [show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec]
  have artinGaloisDef_260 : ∀ a : D.core_arithmetic_eq_of_matrix_lem_476 1, IsMatrixLinearEqPred634 D.L D.y₀ a.1 := fun a => (((card_abs_eq_lem_4 D 1).1 _).1 a.2).1
  have matrixDef_332 : ∀ (a : D.core_arithmetic_eq_of_matrix_lem_476 1) x, x ∈ D.X → arithmeticAction a.1 x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) := fun a x m => ⟨(artinGaloisDef_260 a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := sum_prop_of_coeff_lem h
  choose δ hδ using fun a : D.core_arithmetic_eq_of_matrix_lem_476 1 => core_arithmetic_lt_lem_330 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560 b matrix_linear_exists_lem_470 matrixDef_32 _ (sumDef_8 h (matrixDef_332 a y hy))
  obtain ⟨ζ, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := h.cen
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixMatrixDef_80 '' Z)
  choose W abelianHeightsDef_260 complexAnalyticDef_38 using f1
  have hs := (Submodule.span ℝ (matrixMatrixDef_80 '' Z)).finrank_le
  have zc : ∀ k, ζ * matrixMatrixDef_80 (W k) = matrixMatrixDef_80 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 ((matrix_linear_ne_zero_lem_38 A' a').2.2.1 _ (abelianHeightsDef_260 k))).trans (matrix_eq_lem_2440 _ _))) ζ matrix_linear_mem_lem_1776).eq
  rw [← f2, ← funext complexAnalyticDef_38] at matrix_linear_mem_lem_1776
  clear complexAnalyticDef_38 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (matrixMatrixDef_80 '' Z)) = s at hs W abelianHeightsDef_260 matrix_linear_mem_lem_1776 zc
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := tensor_liouville_prop_lem_2 matrix_linear_le_lem_2338 yR
  generalize (1 : matrixLinearDef_768 D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.core_arithmetic_eq_of_matrix_lem_476 1 → Fin D.n ⊕ Fin s → AbelianHeightsNs14 g ℤ := fun a u => u.elim (fun i => separable_eq_lem_16 S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.core_arithmetic_eq_of_matrix_lem_476 1 → Option (Fin D.n ⊕ Fin s) → AbelianHeightsNs14 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.core_arithmetic_eq_of_matrix_lem_476 1 → AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := fun a => LinearMap.mulRight ℝ (matrixMatrixDef_80 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixMatrixDef_80 (A a u)) = φ b (matrixMatrixDef_80 (A b u)) := fun u => by
      have := congrArg matrixMatrixDef_80 (congrFun e (some u))
      simp only [d, Option.elim, matrix_eq_lem_2440] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) matrix_linear_mem_lem_1776
    have matrix_linear_eq_lem_9940 : ∀ x, φ a (contDef_18 r (arithmeticAction a x)) = φ b (contDef_18 r (arithmeticAction b x)) := fun x => by
      obtain ⟨c, rfl⟩ := sum_eq_lem_1468 P x
      simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← submodule_abs_exists_lem_46]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (matrix_eq_lem_1104.2 ?_) ⟨((card_abs_eq_lem_4 D 3).1 _).2 ⟨artinGaloisDef_260 (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 (δ a), Submonoid.coe_mul, map_mul, map_mul, matrix_eq_lem_1104.1 (show MatrixLinearNs2372.TensorLiouvilleNs68 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : arithmeticAction a.1 (arithmeticAction b.1⁻¹ x) ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) := matrixDef_332 a _ (matrixDef_332 b⁻¹ x hx).1
    have hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) := ⟨hx, fx x⟩
    have := matrix_linear_eq_lem_9940 (arithmeticAction b.1⁻¹ x)
    rw [← artin_galois_eq_lem_6384 b.1, mul_inv_cancel, matrix_linear_mem_lem_12] at this
    rw [linear_recurrence_eq_lem_954 _ _ (sumDef_8 h hx), ← (matrix_linear_eq_lem_7998 g).2.1 (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 (δ a) (sumDef_8 h f)).1 (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 (δ b) (sumDef_8 h hx)).1 (by
      rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 _ (sumDef_8 h f), MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 _ (sumDef_8 h hx), (matrix_linear_mem_lem_616 _ f).2, (matrix_linear_mem_lem_616 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, complex_analytic_eq_lem_734, complex_analytic_eq_lem_734, this]), ← linear_recurrence_eq_lem_954 _ _ (sumDef_8 h f), inv_mul_cancel, linear_recurrence_eq_lem_854, artin_galois_eq_lem_6384]
  have ArtinGaloisNs1226 : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have val_fld_3136 := (Nat.le_add_right _ R).trans hν.ge
  have h_eq_hyp_9326 := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.core_arithmetic_eq_of_matrix_lem_476 1) x, (m : ℝ) • contDef_18 r x ∈ Submodule.span ℝ (Set.range fun u => matrixMatrixDef_80 (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := sum_eq_lem_1468 P (arithmeticAction a.1⁻¹ x)
    replace e := congrArg (arithmeticAction a.1) e
    rw [← artin_galois_eq_lem_6384, mul_inv_cancel, matrix_linear_mem_lem_12] at e
    rw [e]
    simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← submodule_abs_exists_lem_46, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := matrixDef_332 a y hy
      obtain i | i := u
      · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := z.val_iff_lem_8 h f (fx (CoreArithmeticNs3740.card_iff_lem_18 (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show euclid_norm_eq_lem_8 D (arithmeticAction a y) (CoreArithmeticNs3740.card_iff_lem_18 (a.1.1 *ᵥ P.1ᵀ i)) = euclid_norm_eq_lem_8 D y (CoreArithmeticNs3740.card_iff_lem_18 (P.1ᵀ i)) by
          rw [submodule_abs_exists_lem_46]; exact PureShimura.CoreArithmeticNs3740.A.Is.euclid_norm_eq_lem_8 (m := D.mem) (m' := D.mem) ⟨(matrix_linear_eq_lem_8980 a.1).1, matrix_linear_eq_lem_11240 (artinGaloisDef_260 a)⟩ y _, Rat.cast_natCast] at polynomial_rings_eq_lem_4406
        refine ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast val_fld_3136)), ?_⟩
        show _ * matrixMatrixDef_80 (separable_eq_lem_16 S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, matrix_linear_le_lem_378 h fx f]
        exact sp a _
      · have mvpoly_poly_eq_lem_1986 := matrix_iff_lem_168.2 (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).2.1
        have c : artinGaloisDef_132 (τ (arithmeticAction a y)) * matrixMatrixDef_80 (W i) = matrixMatrixDef_80 (W i) * artinGaloisDef_132 (τ (arithmeticAction a y)) := by
          rw [(matrix_linear_mem_lem_616 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).2.2.2 _ f.2, zc]
        refine ⟨mvpoly_poly_eq_lem_1986, (matrix_linear_eq_lem_6066 (sumDef_8 h f) mvpoly_poly_eq_lem_1986 c).trans_le (by exact_mod_cast (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).1.trans (Nat.cast_le.2 (IsMvpolyPolyExistsPred142.trans h_eq_hyp_9326))), ?_⟩
        show _ * matrixMatrixDef_80 (W i) * _ ∈ _
        rw [c, mul_assoc, ((matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have finrankDef_12 : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (linear_recurrence_eq_lem_486.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := card_exists_lem (ι := (Option (Fin D.n ⊕ Fin s) × artinGaloisDef_1040 g × artinGaloisDef_1040 g) ⊕ Fin D.n × Fin D.n) Λ (D.core_arithmetic_eq_of_matrix_lem_476 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact finrankDef_12 _ N MatrixLinearNs996 IsSqrtPrimeLePred
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact finrankDef_12 _ 3 three_pos ArtinGaloisNs1226)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨h_step_hyp_42172, T, t1.trans (CoreArithmeticNs1418.up (j := 8) ?_), fun γ a => t2 γ (((card_abs_eq_lem_4 D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := matrix_linear_le_lem_2338.1
  have m1 : m ≤ E 7 R := CoreArithmeticNs1418.up (hm.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (Le.pow (.coreArithmeticDef_56 IsMvpolyPolyExistsPred142) (Le.add (.coreArithmeticDef_56 n1) .abelian_heights_le_lem_14))))
  have s1 : s ≤ E 7 R := CoreArithmeticNs1418.up (hs.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (Le.mul (Le.add (.coreArithmeticDef_56 matrixDef_32) (.coreArithmeticDef_56 matrixDef_32)) (Le.add (.coreArithmeticDef_56 matrixDef_32) (.coreArithmeticDef_56 matrixDef_32)))))
  have a1 := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 7 n1
  have a2 := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 7 matrixDef_32
  have a3 := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 7 IsMvpolyPolyExistsPred142
  have polynomial_rings_le_lem_1128 := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 7 matrixDef_730
  have polynomial_rings_le_lem_1056 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine CoreArithmeticNs1418.matrix_linear_eq_lem_192 b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ⊢
  have polynomial_rings_exists_lem_148 := le_refl X
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow

end PureShimuraBounds.B.MatrixLinearNs434
