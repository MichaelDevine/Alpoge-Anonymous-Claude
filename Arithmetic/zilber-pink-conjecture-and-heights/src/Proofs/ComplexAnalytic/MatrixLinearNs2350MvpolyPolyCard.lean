import Proofs.MatrixLinear.ConvexMeasureNs386MvpolyPolyMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2350
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)
open MvPolynomial in
theorem mvpoly_poly_card_iff_lem_6 {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ absProdDef Y θ 𝒰 ∧ eval (cardProdDef θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • cardProdDef θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, cardProdDef, MatrixLinearNs2372.F.linear_recurrence_le_lem] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (cardProdDef θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, OptimalSubvarieties.matrix_linear_eq_lem_13820, e, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex PureShimura MixedShimura Filter Topology MixedShimura.CoreArithmeticNs3622 MixedShimura.L MixedShimura.ConvexMeasureNs386
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open OptimalSubvarieties (co matrixLinearDef_1370)
variable {n g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {𝔲 : OptimalSubvarieties.Sub r}
  (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
include artinGaloisDef_260 fx im h₀
theorem exp_norm_exists_lem_6 : ∃ (F' : IsPolynomialRingsEqPred490 n ℂ → MatrixLinearNs718 D μ₀) (η : IsPolynomialRingsEqPred490 n ℚ → IsPolynomialRingsEqPred490 n ℂ → ℝ), (∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, IsFrame D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, IsForm D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → IsPolynomialRingsEqPred490 n ℂ, (∀ u ∈ MatrixLinearNs4, ν u ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) →
      (ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (OptimalSubvarieties.matrixLinearDef_1292 (e.σ (ν u)).1, mvpoly_poly_eq_lem_10 (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(matrixLinearDef_1370 (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex matrix_linear_le_lem_32) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex matrix_linear_le_lem_32) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex matrix_linear_le_lem_32 := by
  have m₀ : μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsFrame D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := artinGaloisDef_260 n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ -(I • mvpoly_poly_eq_lem_10 (t μ)))‖, fun μ m => (polynomial_rings_le_lem_1056 μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.PolynomialRingsNs96 (a2 μ m)))) _ _
      (polynomial_rings_le_lem_1056 μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ MatrixLinearNs4, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex matrix_linear_le_lem_32 := fun c φ h => by
    refine combinatorics_graph_le_lem_722 (pow_mem ((ex matrix_linear_le_lem_32).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (polynomial_rings_le_lem_1128 _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have core_arithmetic_le_lem_5742 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => I • mvpoly_poly_eq_lem_10 (t (ν u)) := .smul (.coreArithmeticDef_34 fun i => .convexMeasureDef_16 (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have core_arithmetic_le_lem_5916 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.matrix_linear_prop_of_mvpoly_poly_lem_16 l).core_arithmetic_prop_lem_12 core_arithmetic_le_lem_5742).IsSumPrimeExistsPred2 fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace core_arithmetic_le_lem_5916 : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex matrix_linear_le_lem_32 := norm_iff_lem_24.2 fun i => core_arithmetic_le_lem_5916 (LinearMap.proj i)
  replace core_arithmetic_le_lem_5916 : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex matrix_linear_le_lem_32 := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex matrix_linear_le_lem_32).smul_mem (pow_mem (add_mem (one_mem _) core_arithmetic_le_lem_5916) N) (C' : ℂ)
  have core_arithmetic_le_lem_306 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (A (ν u))⁻¹.map ofReal := .matrixDef fun i j => polynomial_rings_iff_of_norm_lem core_arithmetic_le_lem_5916 fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have core_arithmetic_le_lem_2382 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => ad D.L ℂ (-(I • mvpoly_poly_eq_lem_10 (t (ν u)))) := core_arithmetic_le_lem_5742.matrix_linear_prop_of_mvpoly_poly_lem_16 (PureShimura.L.matrixDef_478 D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((ComplexAnalyticNs166.const 1).add core_arithmetic_le_lem_2382).mvpoly_poly_eq_lem_4.mul (core_arithmetic_le_lem_306.mvpoly_poly_eq_lem_4.mul (.const (of F)))).artinGaloisDef_934, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖matrix_det_eq_lem_2 ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [mvpoly_poly_eq_lem_10] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) {Γ} (gp : e.IsComplexAnalyticIffPred M Γ) {c h_step_hyp_5426 h_step_hyp_7054} (tac_step_4 : OptimalSubvarieties.CoreArithmeticNs3170 g M c h_step_hyp_5426) (b : B.D.Base M θ h_step_hyp_7054) (k : ℕ)
  (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) {G : ComplexAnalyticNs6.CoreArithmeticNs1034} {Φ π} (h : MatrixLinearNs556 M (e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) G Φ π)
include a y deriv_norm_integral_le_lem_2 gp tac_step_4 b h
theorem analytic_norm_sum_iff_lem {c₀ : OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, ComplexAnalyticNs6.ArtinGaloisNs2378 U Ψ ∧ ∀ f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ,
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, IsFrame D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := deriv_norm_integral_le_lem_2 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ := mvpoly_poly_mem_of_deg_lem a (a.b.val_fld_5832 g r M _ h_step_hyp_5426 tac_step_4)
  obtain ⟨j, ideal_zmod_eventually_lem, hj⟩ := b.full
  obtain ⟨F₁, η, f1, val_fld_3528, f2, linear_recurrence_eq_lem_228⟩ := exp_norm_exists_lem_6 artinGaloisDef_260 fx im h₀ e
  have X : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 polynomial_rings_not_lem_24 using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * schemesCurvesDef_666 σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := o.core_arithmetic_eq_lem_23120 β xl
    obtain ⟨core_arithmetic_le_lem_2118, core_arithmetic_le_lem_5120⟩ := linear_recurrence_eq_lem_228 _ (fun u m => n1 _ (xl.2.1 m)) (t1.IsSumPrimeExistsPred2 fun u m => by rw [polynomial_rings_not_lem_24 _ (xl.2.1 m)])
      fun i j => combinatorics_graph_le_lem_722 (t2 i j) fun u _ m => by rw [polynomial_rings_not_lem_24 _ (xl.2.1 m)]
    have core_arithmetic_le_lem_310 := sum_mem fun χ (_ : χ ∈ s) => core_arithmetic_le_lem_5120 χ
    rw [Finset.sum_fn] at core_arithmetic_le_lem_310
    exact norm_iff_lem_88.1 (mul_mem (pow_mem (mul_mem (pow_mem core_arithmetic_le_lem_310 q) (pow_mem (core_arithmetic_iff_lem_114 (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => core_arithmetic_le_lem_2118 x.1 x.2) σ) k)) _) (mul_mem (pow_mem matrix_linear_le_lem_2088 _) (pow_mem matrix_linear_lt_lem_352 _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * schemesCurvesDef_666 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2)))) ^ q * schemesCurvesDef_666 σ (of (F₁ (l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((matrix_linear_eq_lem_4426 fx h₀ hf p (h.matrix_linear_eq_lem_6810 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.matrix_linear_eq_lem_6810 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.matrix_linear_eq_lem_6810 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.matrix_eq_zero_lem_294 fun φ => (Submodule.mem_bot ℚ).1 (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.1 z0 φ)
    rw [PureShimura.L.sum_eq_zero_lem_176, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u1) (((y.lv _ M).1 δ).1 core_arithmetic_eq_lem_20322).1 wittMvpolyPolyDef_84 u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ core_arithmetic_eq_lem_20322 _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((matrix_linear_mem_lem_1144 (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (matrix_linear_eq_lem_120 β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact schemes_curves_eq_lem_2 v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from polynomial_rings_not_lem_24 v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => val_fld_3528 χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (val_fld_3528 χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', PolynomialRingsNs1206.ne', ideal_zmod_eventually_lem.ne']
end MixedShimuraBounds.MatrixLinearNs2350
