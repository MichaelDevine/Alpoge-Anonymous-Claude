import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.PolynomialRings.CoreArithmeticNs226ArtinGaloisNs1034
import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq
import Proofs.ComplexAnalytic.AComplexAnalyticEventually

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.CoreArithmeticNs226
open PureShimura PureShimura.Z PureShimura.Z.CoreArithmeticNs226 Matrix Complex MvPolynomial Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.Z.ConvexMeasureSitesNs
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {s : ℕ} {w : LinearRecurrenceNs138 s} {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → CoreArithmeticNs1920 D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : MatrixLinearNs36 s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : IsPolynomialRingsEqPred490 D.n ℝ} {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
lemma coreArithmeticDef_352 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : IsDiffAbsExistsPred) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (h : LinearRecurrenceNs138 s → ℂ) (f : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → deriv_dvd_lem A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MatrixLinearNs36 s i) * deriv_dvd_lem (submodule_eq_lem_354 s) f p)
    (tb : ∀ y ∈ W, ∃ t, CoreArithmeticNs1730 D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, MatrixLinearNs84 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖deriv_dvd_lem A (polynomial_rings_eq_lem_4394 c g P σ z) w‖ ^ 2 ≤ C * matrixMatrixDef_4 D y * x ^ e)
    (hj : ∀ t, CoreArithmeticNs1730 D t → ∃ (α : CoreArithmeticNs1920 D.n ℚ) (i₀ : κ), MatrixLinearNs2350 D q α ∧ (∀ j, ‖linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (v : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, MatrixLinearNs84 A i (fun w' => linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, MatrixLinearNs84 A i (fun w' => v w' j - c.cd p j) w x') ∧
          normSumProdDef D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    CardStruct150 θ i c₁ W (coreArithmeticDef_2528 θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * ConvexMeasureNs736 θ 𝒯 k (1 + 2 * T.card) y * matrixMatrixDef_4 D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, matrixLinearDef_1292, -⟩ := (cn D).2.2.2.2
  have matrix_det_eq_lem_218 := PolynomialRingsNs1000.matrix_det_eq_lem_218
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 j => ?_⟩
  obtain ⟨x', h_step_hyp_55438, h_step_hyp_22876, IsMvpolyPolyCardExistsPred10⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x combinatorics_graph_le_lem_1364 ((matrix_det_eq_lem_218 D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (matrix_linear_eq_lem_8048 j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (complex_analytic_mem_lem_156 h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w combinatorics_graph_le_lem_1364 analyticAt_const (poly_mem_lem_2 (g := g) (P := P) (σ := σ) finrankDef_12 cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (complex_analytic_mem_lem_156 h))) T.card
  have := abelian_heights_le_of_abs_lem (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * linear_recurrence_le_lem θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [linear_recurrence_le_lem, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq CoreArithmeticNs3500.card_norm_sum_le_lem_8.symm))
    (matrixLinearDef_1292 _ (complex_analytic_mem_lem_156 h)).1.le (matrixLinearDef_1292 _ (complex_analytic_mem_lem_156 h)).2.1 CoreArithmeticNs3500.card_le_lem_1208 (zero_le_one.trans x1) (zero_le_one.trans h_step_hyp_55438)
    (tb z w A x' a combinatorics_graph_le_lem_1364 (c.bij.1 _ h).2.symm v h_step_hyp_55438 h_step_hyp_22876) IsMvpolyPolyCardExistsPred10
  refine (Eq.trans_le ?_ this).trans_eq (by unfold ConvexMeasureNs736; change _ * (normSumProdDef D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show deriv_dvd_lem A (polynomial_rings_eq_lem_4394 c g P σ z) w = _ from e1, coreArithmeticDef_2528, mul_pow, ← pow_mul]
  congr 1; ring

lemma polynomial_rings_eq_of_norm_lem_6 {F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ} (K : CardStruct150 θ i c₁ W F q m e Ψ) {ν : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    CardStruct150 θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, IsMvpolyPolyCardExistsPred10⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (complex_analytic_mem_lem_156 o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [linear_recurrence_le_lem, n, div_zero, mul_zero, norm_zero]; positivity
  have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_right (IsMvpolyPolyCardExistsPred10 A x combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 c₁) (norm_nonneg (ν (c.pt (z w))))
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_right (IsMvpolyPolyCardExistsPred10 A x combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  rw [linear_recurrence_le_lem, div_self n, mul_one] at mvpoly_poly_eq_lem_1986
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mvpoly_poly_eq_lem_1986.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) polynomial_rings_eq_lem_4406
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma matrixMatrixDef_14 (pow : ArtinGaloisStruct596) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (matrixLinearDef_936 : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (mvpoly_poly_ideal_mem_lem_34 : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have IsMvpolyPolyCardExistsPred10 : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (matrixLinearDef_936 γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (matrixLinearDef_936 1)).trans_le (le_ciSup IsMvpolyPolyCardExistsPred10 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (matrixLinearDef_936 γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup IsMvpolyPolyCardExistsPred10 γ).trans (by linarith)) (matrixLinearDef_936 _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 mvpoly_poly_ideal_mem_lem_34.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, ideal_zmod_eventually_lem, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (matrixLinearDef_936 _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ideal_zmod_eventually_lem.ne'
  exact ⟨δ, j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩
variable {C : D.LinearRecurrenceNs6}
lemma matrix_linear_mem_of_norm_lem_8 (cn : IsDiffAbsExistsPred) (det_norm_eq_lem_14 : complexAnalyticDef_18) (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ} (mvpoly_poly_ideal_mem_lem_34 : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_4 D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, ArtinGaloisNs1034 D (fun y => C₀ * ConvexMeasureNs736 (C.θ 3) (C.𝒯 3) k n y * matrixMatrixDef_4 D y ^ e) e u := by
  obtain ⟨C₁, h⟩ := det_norm_eq_lem_14 D _ _ _ k (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 (e + n)
  have matrixLinearDef_936 : ∀ y, 0 ≤ matrixMatrixDef_4 D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((matrixLinearDef_936 _).trans (hu _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (polynomial_rings_le_lem_1384 n)) (matrixLinearDef_936 y), mvpoly_poly_ideal_mem_lem_34.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have matrix_linear_le_lem_2040 := CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 (arithmeticAction δ y)
  have polynomial_rings_le_lem_1078 : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k := le_add_of_nonneg_right (by unfold CombinatoricsGraphNs1064.matrixMatrixDef_4; positivity)
  have mvpoly_poly_eq_lem_1986 : ConvexMeasureNs736 (C.θ 3) (C.𝒯 3) k n y * (1 + ‖arithmeticAction δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [ConvexMeasureNs736, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ matrix_linear_le_lem_2040 (e.le_add_right n)) (pow_le_pow_right₀ polynomial_rings_le_lem_1078 (n.le_add_left e))
      (by positivity) (by positivity)) CoreArithmeticNs3500.card_le_lem_1208
  have polynomial_rings_eq_lem_4406 := (le_mul_of_one_le_right (polynomial_rings_le_lem_1384 n) (one_le_pow₀ matrix_linear_le_lem_2040)).trans mvpoly_poly_eq_lem_1986
  simp only [fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => polynomial_rings_eq_lem_4214 cn (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 C0) (hu y m γ) (matrixLinearDef_936 _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)⁻¹, fun γ => ?_⟩
  have := hu _ (polynomial_rings_mem_lem_224 d m) (γ * (⟨δ, d⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)⁻¹)
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, show (γ * (⟨δ, d⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (polynomial_rings_le_lem_1384 n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 C0) (u0 _)

lemma sum_le_lem_254 {Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ} {e : ℕ} {u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ} (J : ArtinGaloisNs1034 D Ψ e u) (δ : D.core_arithmetic_eq_of_matrix_lem_476 3) {V : ℝ} (v : 0 ≤ V) :
    (ArtinGaloisNs1034 D (fun y => V * Ψ (arithmeticAction δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (arithmeticAction δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ} {Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ}
  {u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ} {p : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} (K : CardStruct150 (C.θ 3) i c₁ (D.submoduleAbsDef U p) F q m e' Ψ) (J : ArtinGaloisNs1034 D Ψ e u)
  (L : ConvexMeasureCellNs8 M 𝒜) (PolynomialRingsNs498 : 𝒜 0 = 1) (polynomial_rings_iff_lem_290 : ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1
lemma idealMatrixDetDef {R : ℕ} (hR : m + i + e' ≤ R) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, CoreArithmeticNs3758 c (C.θ 3) c₁ p I z →
      ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ z) (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ≠ 0) :
    IsMvpolyPolyDetExistsPred2 R (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (IsAbsAbsLePred L C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨Ξ, h_step_hyp_60028⟩ : ∃ Ξ : (LinearRecurrenceNs138 s → _) → LinearRecurrenceNs138 s → ℂ, ∀ β w z, SchemesCurvesNs922 c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ z) w :=
    ⟨fun β w => ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ (Classical.epsilon fun z => SchemesCurvesNs922 c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.matrix_linear_eq_of_mvpoly_poly_lem_8 L artin_galois_eq_lem_6632 (Classical.epsilon_spec (p := fun z => SchemesCurvesNs922 c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        complex_analytic_prop_of_sum_lem f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (core_arithmetic_eq_of_matrix_lem_476 D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 hp p0 hT h n m x0 e
    refine ⟨fun β' k => (h_step_hyp_60028 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (h_step_hyp_60028 β w z l).symm, ?_, fun A x combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 j => ?_⟩
    · obtain ⟨v, schemesCurvesDef_666, core_arithmetic_eq_lem_15176⟩ := matrixLinearDef_1486 K J L PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1 h l
      obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (core_arithmetic_eq_lem_15176.and l)
      exact (sum_eq_of_diff_on_diff_lem abelianHeightsDef_526 schemesCurvesDef_666 (fun γ => diff_on_diff_prop_lem_22 f2 fun w' k => ⟨complex_analytic_eventually_lem_4 γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (complex_analytic_mem_lem_84 γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (h_step_hyp_60028 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (complex_analytic_mem_lem_156 l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => (⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [h_step_hyp_60028 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (coreArithmeticDef_106 K J.1 L PolynomialRingsNs498 polynomial_rings_iff_lem_290 l combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := matrix_linear_eq_lem_6612 (c := c) artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 L PolynomialRingsNs498 hp p0 h e
  rw [h_step_hyp_60028 β _ z l, e1]
  exact nz z b

end
end PureShimuraBounds.Z.CoreArithmeticNs226
