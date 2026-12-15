import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.CombinatoricsGraph.MatrixLinearNs310MatrixLinearNs1734
import Proofs.CombinatoricsGraph.MatrixLinearNs310SubmoduleEq242

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310
open Matrix Complex Metric Filter Topology PureShimura PureShimura.ConvexMeasureNs670
open W (CoreArithmeticNs4008 SchemesCurvesNs450)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 rho IsCardProdExistsPred12 ArtinGaloisNs3102 ArtinGaloisStruct496 IsPolynomialRingsIffPred zmodDef_386)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (det_norm_ne_zero_lem core_arithmetic_eq_lem_21562)
open MatrixLinearNs1676.Std (norm_exists_lem_238)
variable {D : PolynomialRingsNs280}

theorem polynomial_rings_le_lem_176 {t : Fin 2 → CoreArithmeticNs1920 D.n ℝ} (h : zmodDef_386 D t) (w : IsPolynomialRingsEqPred490 D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, euclid_norm_eq_lem_8 D D.y₀ (t i *ᵥ v) = euclid_norm_eq_lem_8 D D.y₀ v := fun i => by
    have := norm_exists_lem_238 (h.1 i).1.1 D.y₀ v
    rwa [(h.1 i).2.2.1] at this
  have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
  have p := matrix_linear_eq_of_matrix_lem_4 D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
  have e2 : euclid_norm_eq_lem_8 D D.y₀ ((-2 : ℝ) • v) = 4 * euclid_norm_eq_lem_8 D D.y₀ v := by
    simp only [euclid_norm_eq_lem_8, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, n, n] at p
  have matrix_linear_eq_lem_9940 : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
    have : 0 < euclid_norm_eq_lem_8 D D.y₀ _ := core_arithmetic_le_lem_3336 (sumDef_200 D) m
    linarith
  exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • matrix_linear_eq_lem_9940,
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • matrix_linear_eq_lem_9940⟩)
theorem norm_le_lem_772 {t : Fin 2 → CoreArithmeticNs1920 D.n ℝ} (h : zmodDef_386 D t) {R e : ℕ} (am : MatrixLinearNs298 R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ}
    {μ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have MatrixLinearNs1918 : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((submodule_eq_lem_242 (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => submodule_eq_lem_242 (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, linear_recurrence_eq_lem_486, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.artinGaloisDef_152 D.y₀ *ᵥ β w)) = β w := by
      rw [← N.CoreArithmeticNs322.matrix_eq_lem_994, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact ArtinGaloisNs2444 (polynomial_rings_le_lem_176 h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), linear_recurrence_eq_lem_500 i w]
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := am
  have b := coeff_nat_deg_norm_ne_zero_lem i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) core_arithmetic_ne_zero_lem_70 (LinearMap.ext fun w => z _ (by
      rw [mvpoly_poly_supp_le_lem_98 β.map_add β.map_smul hT, matrix_linear_le_lem_512, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) MatrixLinearNs1918).trans ?_⟩⟩
  · rw [map_add, linear_recurrence_eq_lem_486, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem matrix_linear_mem_lem_2392 (tr : ArtinGaloisNs3102) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (cn : IsDiffAbsExistsPred) (hn : FinrankSubmoduleStruct2) {t : Fin 2 → CoreArithmeticNs1920 D.n ℝ} (h : zmodDef_386 D t) {R : ℕ} (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 R D.n)
    (am : MatrixLinearNs298 R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (IsPolynomialRingsEqPred490 D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = euclid_norm_eq_lem_8 D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : IsMultiplicativeSpectrumPoint (MatrixLinearNs74 gp D) D.X e d) (μ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = sumDef_200 D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(derivDef_10 D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ SchemesCurvesNs450 D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.ComplexAnalyticNs154 f → S.CoreArithmeticNs1670 fun x => f x) ∧
      S.MatrixLinearNs44 (fun g x => IsCardProdExistsPred12 D g x) (fun x => matrixMatrixDef_4 D x) ∧ MatrixLinearNs1734 S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨ArtinGaloisNs2846, nR, c, matrixDef_284, c', h_eq_hyp_1060, -, core_arithmetic_le_lem_4224⟩ := core_arithmetic_le_lem_4224
  obtain ⟨nu, cl⟩ := core_arithmetic_le_lem_4224 D le_rfl
  have ArtinGaloisNs1956 : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) ArtinGaloisNs2846
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 matrixDef_284
  have PolynomialRingsNs2338 : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have PolynomialRingsNs1868 : 2 * 2 ^ c ≤ C := by nlinarith
  have ArtinGaloisNs674 : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right ArtinGaloisNs674 z)
  have deriv_norm_integral_le_lem_2 : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := (gp D).2.2.2.2 _ (sumDef_200 D).2
  have cm : Continuous fun g : CoreArithmeticNs1920 D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, core_arithmetic_exists_lem_920, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨mvpoly_poly_tot_deg_exists_lem_18 (1 : MatrixLinearNs74 gp D), mul_one _, one_mulVec _, (sumDef_200 D).2⟩
  choose d _ _ B h_eq_hyp_6376 hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := artin_galois_eq_lem_7100 hχ (C := R) (by linarith) (Nat.cast_le.2 h_eq_hyp_1060)
  choose ψ p0 p1 p2 core_arithmetic_ne_zero_lem_70 using fun i => artin_galois_eq_lem_7100 (hψ i) (C := R) (by linarith) (Nat.cast_le.2 h_eq_hyp_1060)
  have matrix_linear_eq_lem_4104 : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have coreArithmeticDef_2492 : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have core_arithmetic_le_lem_306 : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(derivDef_10 D D.y₀ (χ a)) ∧ √(derivDef_10 D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, sumDef_200] using (x1 0 matrix_linear_eq_lem_4104).2.2 a m
  have matrix_linear_le_lem_512 : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(derivDef_10 D D.y₀ (ψ i a)) ∧ √(derivDef_10 D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, sumDef_200] using (p1 i 0 matrix_linear_eq_lem_4104).2.2 a m
  have core_arithmetic_le_lem_2382 : ∀ (x : D.X) r, √(derivDef_10 D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(derivDef_10 D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := core_arithmetic_le_lem_5742 x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (core_arithmetic_le_lem_306 a m).1.trans k, (core_arithmetic_le_lem_306 a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 matrix_linear_eq_lem_4104).1
    rw [convex_measure_mem_lem_216 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 matrix_linear_eq_lem_4104).2.1.symm))] at this
    simpa [derivDef_10, euclid_norm_eq_lem_8, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have matrix_linear_le_lem_1332 : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := core_arithmetic_le_lem_2382 _ _ (matrix_linear_le_lem_512 i b (coreArithmeticDef_2492 l)).2 l
    rw [← (p1 i b (coreArithmeticDef_2492 l)).2.1, ← a1, μβ]
    exact ⟨a2, (matrix_linear_le_lem_512 i b (coreArithmeticDef_2492 l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.IsMatrixLinearLePred72 (β a)).1 ⟨a, rfl⟩).1
  have mvpoly_poly_ideal_mem_lem_34 : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := norm_le_lem_772 h am μβ pβ (fun i a l => by
      have k := (tr D D _ (sum_le_lem_556 (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := norm_exists_lem_238 (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (coreArithmeticDef_2492 l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (core_arithmetic_le_lem_2382 ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (core_arithmetic_le_lem_306 a (coreArithmeticDef_2492 l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).IsMatrixLinearLePred72 (β (z i))).2 ⟨pβ _, (matrix_linear_ne_zero_lem_38 i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, matrix_linear_mem_lem_1776], fun i => (submodule_eq_lem_242 (.id ℂ _) (μ.comp (B i)) (fun b l => (matrix_linear_le_lem_1332 i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (matrix_linear_ne_zero_lem_38 i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have IsMatrixSumEqPred2 : ∀ x z : D.X, derivDef_10 D x z = derivDef_10 D z x := fun x z => ((combinatoricsGraphDef_234 D _ x.2).2.2.1 _ z.2).2.2.1
  have matrix_linear_prop_of_submodule_matrix_lem_20 : ∀ (x z : D.X) r, √(derivDef_10 D z x) ≤ r → ∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + r) ^ c * euclid_norm_eq_lem_8 D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (core_arithmetic_eq_zero_lem_926 z v))
  have cmp := fun x z => matrix_linear_prop_of_submodule_matrix_lem_20 x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.ComplexAnalyticNs154 f → ∀ (g : MatrixLinearNs74 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    core_arithmetic_ne_zero_lem_70 i _ (((tr D D _ (sum_le_lem_556 (mvpoly_poly_tot_deg_exists_lem_18 g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → euclid_norm_eq_lem_8 D D.y₀ a ≤ r ^ 2 * euclid_norm_eq_lem_8 D D.y₀ b → ν a ≤ r * ν b := fun abelianHeightsDef_526 l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg abelianHeightsDef_526 (n0 _))).2
  have is : ∀ {g}, g ∈ CoreArithmeticNs4008 D → g *ᵥ D.y₀ = D.y₀ → ∀ v, euclid_norm_eq_lem_8 D D.y₀ (g *ᵥ v) = euclid_norm_eq_lem_8 D D.y₀ v := fun m e v => by
    have := norm_exists_lem_238 ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : MatrixLinearNs74 gp D, κ • sumDef_200 D = sumDef_200 D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := sumDef_200 D, q := fun x z => √(derivDef_10 D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ SchemesCurvesNs450 D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, matrixLinearDef_906 := fun x z => ?_, qs := fun x z => congrArg _ (IsMatrixSumEqPred2 x z), sumDef_142 := fun g x z => ?_
    core_arithmetic_eq_lem_856 := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := matrix_linear_eq_of_mvpoly_poly_lem (sumDef_200 D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := linear_recurrence_eq_lem_320 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), euclid_norm_eq_lem_8 := fun r abelianHeightsDef_526 u hu x l => ?_, prop_fld_28 := x0
    norm_le_fld_2 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    prop_fld_736 := fun x l => core_arithmetic_le_lem_5742 x ⟨x.2, one_mulVec _⟩ (deriv_norm_integral_le_lem_2 l), polynomial_rings_eq_lem_1186 := p0
    norm_le_fld_4 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (matrix_linear_le_lem_512 i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    prop_fld_82 := fun i x m l => p2 i x m (deriv_norm_integral_le_lem_2 l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    artin_galois_eq_of_matrix_lem := fun a => let ⟨b, e, _⟩ := mvpoly_poly_ideal_mem_lem_34 a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, ArtinGaloisNs1956.trans ArtinGaloisNs674, (Nat.cast_le.2 (core_arithmetic_exists_lem_920.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans ArtinGaloisNs674,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s abelianHeightsDef_526 r1 s0 u hu v core_arithmetic_eq_lem_15176 w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε core_arithmetic_eq_lem_15176 p hp => ?_, mvpoly_poly_ideal_mem_lem_34,
    fun i b => up (submodule_eq_lem_242 (μ.comp (B i)) (.id ℂ _) (fun b l => (matrix_linear_le_lem_1332 i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (core_arithmetic_le_lem_3336 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [derivDef_10, euclid_norm_eq_lem_8]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (norm_exists_lem_238 (mvpoly_poly_tot_deg_exists_lem_18 g).1 _ _))
  · have a : √(derivDef_10 D x z) ^ 2 = euclid_norm_eq_lem_8 D x (z - x) := Real.sq_sqrt (core_arithmetic_eq_zero_lem_926 x _)
    have b : √(derivDef_10 D z w) ^ 2 = euclid_norm_eq_lem_8 D z (w - z) := Real.sq_sqrt (core_arithmetic_eq_zero_lem_926 z _)
    have p := matrix_linear_eq_of_matrix_lem_4 x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (IsMatrixSumEqPred2 x z ▸ l) (w - z)
    refine sqrt_eventually_lem C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right PolynomialRingsNs1868 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(derivDef_10 D x z) * √(derivDef_10 D z w)) := by positivity
    rw [add_sq, a, b, derivDef_10]
    linarith [core_arithmetic_eq_zero_lem_926 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (core_arithmetic_eq_zero_lem_926 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ MatrixLinearNs74 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert linear_recurrence_eq_lem_486 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert linear_recurrence_eq_lem_500 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := matrix_linear_eq_of_matrix_lem_4 D.y₀ (x - D.y₀) D.y₀
    have l' : euclid_norm_eq_lem_8 D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ euclid_norm_eq_lem_8 D D.y₀ (x - D.y₀ - D.y₀) := core_arithmetic_eq_zero_lem_926 (sumDef_200 D) _
    have o := (nu _ x.2 D.y₀ (sumDef_200 D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine sqrt_eventually_lem C1 abelianHeightsDef_526 ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right PolynomialRingsNs2338 (sq_nonneg r)]
  · have linear_recurrence_eq_lem_476 : tensorKronecker D D.y₀ = 1 := by simp [tensorKronecker, mvpoly_poly_supp_eq_zero_lem_18, PolynomialRingsNs280.e2, L.sum_eq_zero_lem_176]
    obtain ⟨_, _, matrixLinearDef_936, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.detDef_26 · x.1) (Matrix.map_mul (f := ofRealHom))) ((MatrixLinearNs826.K.IsAbsPropPred42 cn (mvpoly_poly_tot_deg_exists_lem_18 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(matrixLinearDef_936      _ x.2).1, (matrixLinearDef_936 _ x.2).2.1, ?_⟩, fun g => hl _ (det_norm_ne_zero_lem cn _).1, fun g => core_arithmetic_le_lem_5916 _ (det_norm_ne_zero_lem cn _).1⟩
    · have := congrArg norm (((combinatoricsGraphDef_234 D     _ x.2).2.2.1 _ x.2).2.2.2 _ (mvpoly_poly_tot_deg_exists_lem_18 g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (sumDef_200 D).2).2.2.1
      have z : 0 ≤ derivDef_10 D D.y₀ x := core_arithmetic_eq_zero_lem_926 (sumDef_200 D) _
      have g1 : matrixMatrixDef_4 D D.y₀ = 1 :=        by rw [CombinatoricsGraphNs1064.matrixMatrixDef_4, linear_recurrence_eq_lem_476, core_arithmetic_eq_lem_21562 cn (y := D.y₀) (sumDef_200 D).2, norm_one]
      rw [rho, linear_recurrence_eq_lem_476, g1, core_arithmetic_eq_lem_21562 cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (matrixLinearDef_936 _ x.2).1.le)
      change _ ≤ Real.exp (C * √(derivDef_10     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans ArtinGaloisNs674) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (core_arithmetic_eq_lem_15176 w))) (core_arithmetic_eq_lem_15176 w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := linear_recurrence_eq_lem_320 _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((combinatorics_graph_le_lem_418 (sumDef_200 D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨matrix_linear_prop_of_submodule_matrix_lem_20 ⟨_, m⟩ _ _ l w, matrix_linear_prop_of_submodule_matrix_lem_20 _ ⟨_, m⟩ _ (IsMatrixSumEqPred2 _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (core_arithmetic_eq_zero_lem_926 (sumDef_200 D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [abs_le_lem_2294 c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (PolynomialRingsNs1868.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.exp_norm_exists_lem_6 D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 (sumDef_200 D).2).2 linear_recurrence_eq_lem_500
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, euclid_norm_eq_lem_8])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine core_arithmetic_eq_lem_15176 _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : MatrixLinearNs74 gp D).1 ⟨(1 : MatrixLinearNs74 gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end PureShimuraBounds.MatrixLinearNs310
