import Proofs.PolynomialRings.ArtinGaloisNs78MatrixLinear1116

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs746 MixedShimura.CoreArithmeticNs3622 MvPolynomial
open OptimalSubvarieties (co matrixLinearDef_1370 tensorLiouvilleDef_74)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B (CombinatoricsGraphNs332)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)

theorem IsMvpolyPolyCoeffNeZeroPred {X C : ℝ} {a : ℕ} (a0 : a ≠ 0) (h : X ^ a ≤ C) : X ≤ max 1 C :=
  (le_total X 1).elim le_max_of_le_left fun c => le_max_of_le_right ((le_self_pow₀ c a0).trans h)
theorem polynomial_rings_le_lem_1946 {ψ p η J X Y d γ C C₁ C₂ : ℝ} {m N q j a : ℕ} (polynomial_rings_eq_lem_1186 : 0 ≤ ψ) (p0 : 0 ≤ p) (val_fld_3528 : 0 ≤ η) (ConvexMeasureNs1902 : 0 ≤ J) (d0 : 0 ≤ d) (h_det_ne_zero_hyp_26 : 0 ≤ γ)
    (a0 : a ≠ 0) (e : q * m = j * N) (h : ψ ≤ C * X * Y) (h₁ : (p * X) ^ 4 * d ^ (2 * m) ≤ C₁)
    (h₂ : (η * Y) ^ (2 * a) * (J ^ 2 * γ ^ j) ^ (a * N) ≤ C₂) :
    (ψ * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m ≤ C ^ 2 * (max 1 C₁ * max 1 C₂) :=
  calc _ ≤ (C * X * Y * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m := by gcongr
    _ = C ^ 2 * (((p * X) ^ 2 * d ^ m) * ((η * Y) ^ 2 * (J ^ 2 * γ ^ j) ^ N)) := by
      rw [mul_pow d, ← pow_mul γ, e, mul_pow (J ^ 2), ← pow_mul γ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (IsMvpolyPolyCoeffNeZeroPred two_ne_zero (le_of_eq_of_le (by ring) h₁))
      (IsMvpolyPolyCoeffNeZeroPred a0 (le_of_eq_of_le (by rw [mul_pow (_ ^ 2) (_ ^ N), ← pow_mul, ← pow_mul _ N, mul_comm N]) h₂)) (by positivity)
      (zero_le_one.trans (le_max_left _ _))) (sq_nonneg C)
theorem nz {C x y : ℝ} {k : ℕ} (linear_recurrence_eq_lem_476 : k ≠ 0) (h : 1 ≤ C * (x ^ k * y)) : x ≠ 0 ∧ y ≠ 0 :=
  have : x ^ k * y ≠ 0 := right_ne_zero_of_mul (one_pos.trans_le h).ne'
  ⟨ne_zero_pow linear_recurrence_eq_lem_476 (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem polynomial_rings_eq_lem_6198 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (norm_sum_eq_lem_28 : MatrixLinearNs2598) : IsMvpolyPolyAbsEqZeroPred := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 matrix_det_ne_zero_of_lin_indep_lem_4 ab₁ ab₂ matrix_linear_eq_lem_8048 sr fs sc lw δ P ⟨⟨k, abs_mem_lem_220, hP⟩, -⟩
  obtain ⟨q, s, norm_sum_eq_lem_28⟩ := norm_sum_eq_lem_28 n D μ₀ h₀ g r B 𝔲 e
  refine polynomial_rings_eq_lem_3250 (D := D.IsWittSubspaceLePred2) (fun _ => And.left) fun μ₁ m₁ c₁ => ?_
  replace m₁ : μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := m₁
  obtain ⟨a0, h_ne_zero_hyp_606, ideal_zmod_eventually_lem, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.artin_galois_prop_lem_1672.1, sc.artin_galois_prop_lem_1672.2.1, norm_sum_eq_lem_28.le.1⟩
  obtain ⟨U, CoreArithmeticNs2530, IsArtinGaloisEqPred1428, hU⟩ := fs.matrix_linear_le_of_mvpoly_poly_lem_2 _ (IsConvexMeasureExistsPred2 e m₁).1
  obtain ⟨k', coreArithmeticDef_352, h, hh, h0, hH⟩ := sc.matrix_linear_le_of_mvpoly_poly_lem_2 _ (IsConvexMeasureExistsPred2 e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (IsConvexMeasureExistsPred2 e m₁).1).1)
  obtain ⟨h_step_hyp_55408, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (IsConvexMeasureExistsPred2 e m₁).2.1).1)
  have d0 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, 0 < detDef_12 (e.σ μ).1 := fun μ m => (IsConvexMeasureExistsPred2 e m).1.2.2.det_pos
  have matrixLinearDef_936 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, 0 < matrixMatrixDef_4 B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow ideal_zmod_eventually_lem.ne' (right_ne_zero_of_mul (z₂ _ (IsConvexMeasureExistsPred2 e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + k ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ ideal_zmod_eventually_lem).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + k ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ h_ne_zero_hyp_606)))
  let T := WittSubspaceNs282 D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (IsArtinGaloisLtPred2 e (OptimalSubvarieties.suppCoeffDef c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, CombinatoricsGraphNs332 l b (OptimalSubvarieties.suppCoeffDef c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [OptimalSubvarieties.suppCoeffDef], by simp [OptimalSubvarieties.suppCoeffDef]⟩, .abelian_heights_le_lem_14⟩, .computable_eq_lem_50 _ .mvpoly_poly_eq_lem]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .coreArithmeticDef_56 ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(polynomial_rings_eq_lem_3322 artinGaloisDef_260 h₀ e a x M c).ho, (polynomial_rings_eq_lem_3322 artinGaloisDef_260 h₀ e a x M c).primeDef_258⟩, polynomial_rings_eq_lem_774 fun i => CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) (j := 50) matrix_det_ne_zero_of_lin_indep_lem_4 ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [IsArtinGaloisLtPred2, div_eq_mul_inv]
    exact .mul (.mvpoly_poly_eq_lem_14 (.core_arithmetic_prop_lem_8 matrix_det_ne_zero_of_lin_indep_lem_4 cr fun p => .mul (v p) (.core_arithmetic_prop_lem_8 matrix_det_ne_zero_of_lin_indep_lem_4 cr fun p' => .mul (.coreArithmeticDef_56 (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, PureShimuraBounds.B.abs_iff_lem_140.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .abelian_heights_le_lem_14⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨polynomial_rings_eq_lem_5252 a x artinGaloisDef_260 h₀ e (sc.artin_galois_prop_lem_1672.2.2.2 c), polynomial_rings_eq_lem_1442 _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : IsArtinGaloisLtPred2 e (OptimalSubvarieties.suppCoeffDef none) = 0 := funext fun _ => by simp [IsArtinGaloisLtPred2, show OptimalSubvarieties.suppCoeffDef (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (WittSubspaceNs282.prod_eq_lem_2 (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (WittSubspaceNs282.core_arithmetic_prop_lem_8 (polynomial_rings_eq_lem_1442 _ 0) h.support fun β m => by simpa using WittSubspaceNs282.core_arithmetic_eq_lem_20320 T₂ hh m)
  obtain ⟨S, ψ, p, eq⟩ := WittSubspaceNs282.convex_measure_eq_lem_120 (fun c : _ × κ => (T₁ c.1).mul (T₂ c.2)) hP (((T₁ c₀).pow i₁).mul ((T₂ h_step_hyp_55408).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero] at p
  have matrix_eq_zero_lem_168 : B.D.ComplexAnalyticNs154 fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.artin_galois_prop_lem_1672.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose! f f₁ f₂ using fun c (m : c ∈ S) => matrixLinearDef_1116 a artinGaloisDef_260 h₀ e norm_sum_eq_lem_28 lw (a₁ * (j * (δ + b))) (((p c m).mul T₃).polyDef_88.mul (polynomial_rings_eq_lem_5252 a x artinGaloisDef_260 h₀ e matrix_eq_zero_lem_168))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (IsConvexMeasureExistsPred2 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (IsConvexMeasureExistsPred2 e m').2.1
      have y₁ : (e.σ μ).1 = MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ').1 := by rw [y, matrix_linear_eq_lem_120]
      have y₂ : (e.σ μ).2 = arithmeticAction δ' (e.σ μ').2 := by rw [y, matrix_linear_eq_lem_120]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c m).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show k + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show k + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c m).IsMvpolyPolyCardExistsPred10
      obtain ⟨C₁, b₁⟩ := hU (k + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (k + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (polynomial_rings_le_lem_1946 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (matrixLinearDef_936 μ m).le h_ne_zero_hyp_606.ne' (by ring) (hC μ) (b₁ _ (IsConvexMeasureExistsPred2 e m).1 y) (b₂ _ (IsConvexMeasureExistsPred2 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (matrixLinearDef_936 μ m) q)
  have IsMvpolyPolyCardExistsPred10 := matrix_det_ne_zero_of_lin_indep_lem_4.mono (le_add_self : b ≤ δ + b)
  have core_arithmetic_eq_lem_4396 : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (core_arithmetic_eq_lem_4396 ab₁) (.mul (core_arithmetic_eq_lem_4396 matrix_linear_eq_lem_8048) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 1 le_rfl)))
  have abelianHeightsDef_260 : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .coreArithmeticDef_56 (CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 le_add_self)
  refine ⟨fun μ => (∑ c ∈ S, ψ c μ) * ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)),
    ⟨_, matrix_linear_eq_lem_192 IsMvpolyPolyCardExistsPred10 (.mul (.core_arithmetic_le_lem_78 norm_sum_eq_lem_28.le.2 (.add (core_arithmetic_eq_lem_4396 sr.2.1) .abelian_heights_le_lem_14)) m1.mono), S, f, fun c m => ⟨fun i => ?_, mvpoly_poly_eq_lem_1210 (by simpa only [add_zero] using f₁ c m),
      fun _ _ y z => by rw [show y = 0 from z, dotProduct_zero, dotProduct_zero]⟩, fun μ F c => ?_⟩, ?_, fun ν m => ?_⟩
  · obtain ⟨z, y, w⟩ := (p c m).ht i
    exact PureShimuraBounds.B.abs_iff_lem_140.2 ⟨z, _, y.trans (matrix_linear_eq_lem_192 IsMvpolyPolyCardExistsPred10 (.mul (.core_arithmetic_le_lem_78 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .abelian_heights_le_lem_14 m1.mono)) (.mul abelianHeightsDef_260 abelianHeightsDef_260.core_arithmetic_eq_lem_178))),
      Nat.factorial_pos _, matrix_linear_eq_lem_192 IsMvpolyPolyCardExistsPred10 abelianHeightsDef_260.core_arithmetic_eq_lem_178, w⟩
  · rw [Finset.sum_congr rfl fun y m => f₂ y m μ F c, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (norm_sum_eq_lem_28.ne μ F c))]
  · exact mul_ne_zero (mul_ne_zero ((eq μ₁).trans_ne (mul_ne_zero (fun z => c₁ ⟨m₁, z⟩) (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀'))))
      (mul_ne_zero IsArtinGaloisEqPred1428 h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (IsConvexMeasureExistsPred2 e m₁).2.1).2))))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((eq ν).trans (mul_eq_zero_of_left m.2 _)) _) _

end MixedShimuraBounds.ArtinGaloisNs78
