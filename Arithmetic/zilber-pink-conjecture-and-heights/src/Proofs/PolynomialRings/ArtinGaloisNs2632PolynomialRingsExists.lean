import Proofs.MatrixLinear.QMatrixLinearNs1998
import Proofs.PolynomialRings.ArtinGaloisNs78MvpolyPolyCoeff
import Proofs.PolynomialRings.ArtinGaloisNs78Mono
import Proofs.PolynomialRings.PolynomialRingsNs2224AbelianHeightsLe
import Proofs.CoreArithmetic.WittSubspaceNs918CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.ArtinGaloisNs2632
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs746 MixedShimura.CoreArithmeticNs3622 MvPolynomial MixedShimuraBounds.ArtinGaloisNs78
open OptimalSubvarieties (co matrixLinearDef_1370 tensorLiouvilleDef_74)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B (CombinatoricsGraphNs332)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)

def IsPolynomialRingsExistsPred440 : Prop := IsSubmoduleLtPred2 fun n D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ, 1 ≤ δ → ∀ μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ k ≤ E 2 (δ + b),
  ∃ (χ : κ → IsPolynomialRingsEqPred490 n ℚ) (f : κ → MixedShimura.MatrixLinearNs718 D μ₀ → ℂ), (∀ i, MixedShimuraBounds.AbelianHeightsNs252 (E 2 (δ + b)) (χ i) ∧ IsForm D μ₀ Γ k (χ i) (f i)) ∧
    ∀ μ Y, IsFrame D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * Θ (e.σ μ) i

theorem polynomial_rings_eq_lem_2536 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (norm_sum_eq_lem_28 : MatrixLinearNs2598) : IsPolynomialRingsExistsPred440 := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 matrix_det_ne_zero_of_lin_indep_lem_4 ab₁ ab₂ matrix_linear_eq_lem_8048 sr fs sc lw δ abs_mem_lem_220 μ₁ m₁
  obtain ⟨q, s, norm_sum_eq_lem_28⟩ := norm_sum_eq_lem_28 n D μ₀ h₀ g r B 𝔲 e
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
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + 1 ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ ideal_zmod_eventually_lem).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + 1 ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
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
  have p := fun c : _ × κ => ((T₁ c.1).mul (T₂ c.2)).mul (((T₁ c₀).pow i₁).mul ((T₂ h_step_hyp_55408).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero, smul_zero] at p
  have matrix_eq_zero_lem_168 : B.D.ComplexAnalyticNs154 fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.artin_galois_prop_lem_1672.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose f f₁ f₂ using fun c => matrixLinearDef_1116 a artinGaloisDef_260 h₀ e norm_sum_eq_lem_28 lw (a₁ * (j * (δ + b))) (((p c).mul T₃).polyDef_88.mul (polynomial_rings_eq_lem_5252 a x artinGaloisDef_260 h₀ e matrix_eq_zero_lem_168))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (IsConvexMeasureExistsPred2 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (IsConvexMeasureExistsPred2 e m').2.1
      have y₁ : (e.σ μ).1 = MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ').1 := by rw [y, matrix_linear_eq_lem_120]
      have y₂ : (e.σ μ).2 = arithmeticAction δ' (e.σ μ').2 := by rw [y, matrix_linear_eq_lem_120]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show 1 + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show 1 + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c).IsMvpolyPolyCardExistsPred10
      obtain ⟨C₁, b₁⟩ := hU (1 + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (1 + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (polynomial_rings_le_lem_1946 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (matrixLinearDef_936 μ m).le h_ne_zero_hyp_606.ne' (by ring) (hC μ) (b₁ _ (IsConvexMeasureExistsPred2 e m).1 y) (b₂ _ (IsConvexMeasureExistsPred2 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (matrixLinearDef_936 μ m) q)
  have IsMvpolyPolyCardExistsPred10 := matrix_det_ne_zero_of_lin_indep_lem_4.mono (le_add_self : b ≤ δ + b)
  have core_arithmetic_eq_lem_4396 : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (core_arithmetic_eq_lem_4396 ab₁) (.mul (core_arithmetic_eq_lem_4396 matrix_linear_eq_lem_8048) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 1 le_rfl)))
  have abelianHeightsDef_260 : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .coreArithmeticDef_56 (CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 le_add_self)
  refine ⟨_, matrix_linear_eq_lem_192 IsMvpolyPolyCardExistsPred10 (.mul (.core_arithmetic_le_lem_78 norm_sum_eq_lem_28.le.2 (.add (core_arithmetic_eq_lem_4396 sr.2.1) .abelian_heights_le_lem_14)) m1.mono), _, f,
    fun c => ⟨fun i => ?_, by simpa only [add_zero] using f₁ c⟩, fun μ Y c => ⟨co M (e.σ μ).1 c₀ ^ i₁ * t (e.σ μ).2 h_step_hyp_55408 ^ i₂ *
      ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)) /
        schemesCurvesDef_666 s (of Y) ^ (a₁ * (j * (δ + b))), ?_, fun i => (f₂ i μ Y c).trans (by rw [artin_galois_exists_lem_240]; ring)⟩⟩
  · obtain ⟨z, y, w⟩ := (p c).ht i
    exact PureShimuraBounds.B.abs_iff_lem_140.2 ⟨z, _, y.trans (matrix_linear_eq_lem_192 IsMvpolyPolyCardExistsPred10 (.mul (.core_arithmetic_le_lem_78 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .abelian_heights_le_lem_14 m1.mono)) (.mul abelianHeightsDef_260 abelianHeightsDef_260.core_arithmetic_eq_lem_178))),
      Nat.factorial_pos _, matrix_linear_eq_lem_192 IsMvpolyPolyCardExistsPred10 abelianHeightsDef_260.core_arithmetic_eq_lem_178, w⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀')) (mul_ne_zero IsArtinGaloisEqPred1428 h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (IsConvexMeasureExistsPred2 e m₁).2.1).2)))))
      (pow_ne_zero _ (norm_sum_eq_lem_28.ne _ Y c))

theorem linear_recurrence_le_lem (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (fst : IsPolynomialRingsExistsPred64) (sr : mvpolyPolyDef_184) (F : ℕ → ℕ) (S : WittSubspaceNs1120) (G : PureShimuraBounds.PolynomialRingsNs712 F)
    (nm : PureShimuraBounds.ExplicitInequalities F S) : MvpolyPolyAnalyticStruct4 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) S := by
  intro n D μ₀ p g r B 𝔲 e R M Γ polynomial_rings_eq_lem_2330 lv submodule_iff_lem_122 gp μ₁ m₁
  have h_le_hyp_9428 : 65536 ≤ R := polynomial_rings_eq_lem_2330.2.2.1.1.1
  have abelian_heights_eq_lem_2914 := WittSubspaceNs918.primeCardDef lv
  obtain ⟨-, ⟨k, kl, bs⟩, -⟩ := nm.nm B.D M R polynomial_rings_eq_lem_2330.2.2.1.1 ⟨lv.1, abelian_heights_eq_lem_2914, submodule_iff_lem_122⟩
  have r1 := (core_arithmetic_le_lem_4074 G R).le
  have r2 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 (F R)
  obtain ⟨a₁, al, fs⟩ := fst g M r (F R) lv ⟨(CoreArithmeticNs1418.matrix_linear_le_lem_1746 95 submodule_iff_lem_122).trans (core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_rfl), polynomial_rings_eq_lem_2330.2.1.trans r1⟩
  have matrix_linear_le_lem_238 : E 3 R ≤ E 1 (F R) := (core_arithmetic_le_lem_354 G (m := 0) h_le_hyp_9428 le_rfl).trans r2
  have polynomial_rings_not_lem_24 : E 1 (F R) ≤ F^[2] R := core_arithmetic_le_lem_354 G (m := 1) (h_le_hyp_9428.trans r1) le_rfl
  generalize E 1 (F R) = b at r2 al fs matrix_linear_le_lem_238 polynomial_rings_not_lem_24
  have matrix_det_ne_zero_of_lin_indep_lem_4 : 65536 ≤ b := h_le_hyp_9428.trans (r1.trans r2)
  have l : E 2 (1 + b) ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 F R := (core_arithmetic_le_lem_354 G (m := 3) (le_add_left matrix_det_ne_zero_of_lin_indep_lem_4) ((show 1 + b ≤ F b by have := core_arithmetic_le_lem_4074 G b; omega).trans
    (core_arithmetic_le_lem_6324 G polynomial_rings_not_lem_24))).trans (core_arithmetic_le_lem_5572 G (by norm_num) R)
  obtain ⟨j, matrix_det_prod_ne_zero_lem, χ, f, u, v⟩ := polynomial_rings_eq_lem_2536 a x artinGaloisDef_260 norm_sum_eq_lem_28 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ matrix_det_ne_zero_of_lin_indep_lem_4 al (by omega) (kl.trans r2)
    ((sr n D μ₀ p g r B 𝔲 e R polynomial_rings_eq_lem_2330).mono matrix_linear_le_lem_238) fs (PolynomialRingsNs2224.coeffSumDef_2 (b := b) x IsNormLePred22 lv.1 abelian_heights_eq_lem_2914 (by omega) bs) (fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩)
    1 le_rfl μ₁ m₁
  exact ⟨j, matrix_det_prod_ne_zero_lem.trans l, χ, f, fun i => ⟨fun c => ⟨((u i).1 c).1.trans l, ((u i).1 c).2.trans l⟩, (u i).2⟩, v⟩
end MixedShimuraBounds.Q.ArtinGaloisNs2632
