import Proofs.MatrixLinear.RLinearRecurrenceEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.RAbsLeSubmodule
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up matrix_eq_lem_1104)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}
theorem matrix_linear_eq_lem_9398 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_10620 : MatrixLinearNs1074) (mvpolyPolyDef_720 : MatrixLinearNs1016) : MatrixLinearNs2050 := fun n g q => by
  obtain ⟨c, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 matrix_linear_exists_lem_470 core_arithmetic_eq_lem_10620 n g q
  obtain ⟨c₁, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h l1 N MatrixLinearNs996 => ?_⟩
  have fx : ∀ v, artin_galois_iff_lem_86 l *ᵥ v = v := fun v => by rw [l1, show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec]
  have cm : ∀ γ, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, IsConvexMeasureExistsPred82, -⟩ := mvpolyPolyDef_720 D B n1 s1 linear_recurrence_eq_lem_486 B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fx _⟩
  obtain ⟨m, V, R, z, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h
  obtain ⟨⟨t, -, t2, -, matrix_linear_lt_lem_352⟩, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := matrix_linear_exists_lem_476 y hy IsConvexMeasureExistsPred82
  choose _ δ hδ using fun a : D.core_arithmetic_eq_of_matrix_lem_476 3 => matrix_linear_exists_lem_476 _ (matrix_linear_mem_lem_160 a.2 (cm _) hy) (matrix_linear_eq_lem_6378 a.2 IsConvexMeasureExistsPred82)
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
  let d : D.core_arithmetic_eq_of_matrix_lem_476 3 → Option (Fin D.n ⊕ Fin s) → AbelianHeightsNs14 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => separable_eq_lem_16 R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (matrixLinearDef_768 D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ CoreArithmeticInjNs2 h N := ⟨(CoreArithmeticInjNs2 h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.core_arithmetic_eq_of_matrix_lem_476 3 → AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := fun a => LinearMap.mulRight ℝ (matrixMatrixDef_80 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixMatrixDef_80 (u.elim (fun i => separable_eq_lem_16 R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (matrixMatrixDef_80 (u.elim (fun i => separable_eq_lem_16 R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg matrixMatrixDef_80 (congrFun e (some u))
      simp only [d, Option.elim, matrix_eq_lem_2440] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) matrix_linear_mem_lem_1776
    have matrix_linear_eq_lem_9940 : ∀ x, φ a (contDef_18 r (arithmeticAction a x)) = φ b (contDef_18 r (arithmeticAction b x)) := fun x => by
      obtain ⟨c, rfl⟩ := sum_eq_lem_1468 P x
      simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← submodule_abs_exists_lem_46]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), matrix_eq_lem_1104.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 (δ a), Submonoid.coe_mul, map_mul, map_mul, matrix_eq_lem_1104.1 (show MatrixLinearNs2372.TensorLiouvilleNs68 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := matrix_linear_mem_lem_160 a.2 (cm _) (matrix_linear_mem_lem_160 (inv_mem b.2) (cm _) hx)
    have := matrix_linear_eq_lem_9940 (arithmeticAction b.1⁻¹ x)
    rw [← artin_galois_eq_lem_6384 b.1, mul_inv_cancel, matrix_linear_mem_lem_12] at this
    rw [linear_recurrence_eq_lem_954 _ _ (sumDef_8 h hx), ← (matrix_linear_eq_lem_7998 g).2.1 (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 (δ a) (sumDef_8 h f)).1 (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 (δ b) (sumDef_8 h hx)).1 (by
      rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 _ (sumDef_8 h f), MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 _ (sumDef_8 h hx), (matrix_linear_mem_lem_616 _ f).2, (matrix_linear_mem_lem_616 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, complex_analytic_eq_lem_734, complex_analytic_eq_lem_734, this]), ← linear_recurrence_eq_lem_954 _ _ (sumDef_8 h f), inv_mul_cancel, linear_recurrence_eq_lem_854, artin_galois_eq_lem_6384]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := IsArtinGaloisLtPred2 (ι := Option (Fin D.n ⊕ Fin s) × artinGaloisDef_1040 g × artinGaloisDef_1040 g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := matrix_linear_mem_lem_160 a.2 (cm _) hy
    push_cast at t t2 matrix_linear_lt_lem_352 hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 matrix_linear_lt_lem_352 hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, PolynomialRingsNs660 (matrixMatrixDef_80 A) → val_iff_lem_8 (artinGaloisDef_132 (τ (arithmeticAction a y))) (matrixMatrixDef_80 A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (abs_le_lem_1710 t (by
        have := (hδ a).hA _ s i j
        rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := z.val_iff_lem_8 h f (fx (card_iff_lem_18 (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show euclid_norm_eq_lem_8 D (arithmeticAction a y) (card_iff_lem_18 (a.1.1 *ᵥ P.1ᵀ i)) = euclid_norm_eq_lem_8 D y (card_iff_lem_18 (P.1ᵀ i)) by rw [submodule_abs_exists_lem_46]; exact matrix_linear_eq_lem_13530 a.2 y _] at polynomial_rings_eq_lem_4406
      exact k _ mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406.trans ((matrix_linear_le_lem_98 t (matrix_linear_lt_lem_352.trans_eq (pow_one T).symm) (matrix_linear_le_lem_98 t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (core_arithmetic_le_lem_3396 hy.1 _)) (mul_nonneg (sq_nonneg _) (core_arithmetic_le_lem_3396 hy.1 _))).trans (computable_le_lem_16 t (by omega))))
    · have mvpoly_poly_eq_lem_1986 := matrix_iff_lem_168.2 (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).2.1
      refine k _ mvpoly_poly_eq_lem_1986 ((matrix_linear_eq_lem_6066 (sumDef_8 h f) mvpoly_poly_eq_lem_1986 ?_).trans_le (le_trans (by exact_mod_cast (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(matrix_linear_mem_lem_616 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace core_arithmetic_le_lem_2850 := core_arithmetic_le_lem_2850.trans (abelian_heights_le_lem_14 B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at core_arithmetic_le_lem_2850 ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩
end PureShimura.CoreArithmeticNs3740.R
