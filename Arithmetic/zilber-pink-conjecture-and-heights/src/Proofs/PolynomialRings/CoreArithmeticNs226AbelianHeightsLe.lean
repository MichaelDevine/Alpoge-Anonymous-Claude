import Proofs.ComplexAnalytic.CoreArithmeticNs226ComplexAnalyticExists
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.CoreArithmeticNs226
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.Z.ConvexMeasureSitesNs
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {s : ℕ} {w : LinearRecurrenceNs138 s} {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → CoreArithmeticNs1920 D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : MatrixLinearNs36 s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : IsPolynomialRingsEqPred490 D.n ℝ} {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)}

lemma abelian_heights_le_of_abs_lem {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (coreArithmeticDef_1180 : x ≤ E * a ^ τ) (matrixLinearDef_936 : 0 ≤ g)
    (g1 : g ≤ 1) (PolynomialRingsNs1206 : 0 ≤ E) (MatrixLinearNs766 : 0 ≤ X) (PolynomialRingsNs1846 : 0 ≤ X') (mvpoly_poly_eq_lem_1986 : V ^ 2 ≤ C * g * X' ^ e)
    (polynomial_rings_eq_lem_4406 : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (mvpoly_poly_eq_lem_1986.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) matrixLinearDef_936 g1, mul_nonneg (pow_nonneg matrixLinearDef_936 k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg matrixLinearDef_936 k) a0]
  have h3 := polynomial_rings_eq_lem_4406.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg MatrixLinearNs766 e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def coreArithmeticDef_2528 (n : ℕ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) (w : LinearRecurrenceNs138 s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * deriv_dvd_lem (submodule_eq_lem_354 s) (polynomial_rings_eq_lem_4394 c g P σ z) w ^ n
variable (θ 𝒯 k) in
def ConvexMeasureNs736 (n : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := normSumProdDef D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * matrixMatrixDef_4 D y ^ k) ^ n
lemma polynomial_rings_le_lem_1384 (n : ℕ) : 0 ≤ ConvexMeasureNs736 θ 𝒯 k n y := mul_nonneg CoreArithmeticNs3500.card_le_lem_1208 (by unfold CombinatoricsGraphNs1064.matrixMatrixDef_4; positivity)
lemma polynomial_rings_eq_lem_4214 (cn : IsDiffAbsExistsPred) (b : D.Base 3 θ 𝒯) (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => θ y i) {γ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) (n : ℕ) :
    ConvexMeasureNs736 θ 𝒯 k n (arithmeticAction γ y) = ConvexMeasureNs736 θ 𝒯 k n y := by
  rw [ConvexMeasureNs736, ConvexMeasureNs736, PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 b m h, CoreArithmeticNs3500.core_arithmetic_ne_zero_lem_298 polynomial_rings_iff_lem_218 h m, ← (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma polynomial_rings_lt_lem_232 (n : ℕ) (z z' : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) (w : LinearRecurrenceNs138 s) (e : z =ᶠ[𝓝 w] z') : coreArithmeticDef_2528 θ g P σ T c₁ n z w = coreArithmeticDef_2528 θ g P σ T c₁ n z' w := by
  rw [coreArithmeticDef_2528, coreArithmeticDef_2528, e.self_of_nhds, det_eq_lem_24 fun μ => e.mono fun w' h => ?_]
  unfold polynomial_rings_eq_lem_4394
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma polynomial_rings_eq_lem_5420 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : f ∈ D.IsNormAbsExistsPred8) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (finrankDef_12 D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma poly_mem_lem_2 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : IsDiffAbsExistsPred) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : MatrixLinearNs36 s i) : AnalyticAt ℂ (polynomial_rings_eq_lem_4394 c g P σ z μ) w := by
  unfold polynomial_rings_eq_lem_4394
  cases σ μ
  exacts [polynomial_rings_eq_lem_5420 finrankDef_12 (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma polynomial_rings_prop_lem_1864 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : IsDiffAbsExistsPred) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) (w : LinearRecurrenceNs138 s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (coreArithmeticDef_2528 θ g P σ T c₁ n z) w :=
  ((polynomial_rings_eq_lem_5420 finrankDef_12 (b.artin_galois_prop_lem_1672 c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => polynomial_rings_eq_lem_5420 finrankDef_12 (b.artin_galois_prop_lem_1672 j) a m).pow 2)).mul
    ((matrix_det_eq_lem_192 analyticAt_const (poly_mem_lem_2 finrankDef_12 cn a m)).pow n)
variable (θ i c₁ W) in
def CardStruct150 (F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ) (q m e : ℕ) (Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, MatrixLinearNs2350 D q α ∧ (∀ j, ‖linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, MatrixLinearNs84 A i (fun w' => linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * linear_recurrence_le_lem θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma coreArithmeticDef_352 (mvpoly_poly_coeff_eq_zero_lem_24 : IsDerivInjExistsPred) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : IsDiffAbsExistsPred) (matrix_det_eq_lem_218 : IsMvpolyPolyDetMemPred) (idealSubmoduleDef : IsComplexAnalyticEqPred252) (b : D.Base 3 θ 𝒯) (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, CoreArithmeticNs1730 D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, MatrixLinearNs84 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖deriv_dvd_lem A (polynomial_rings_eq_lem_4394 c g P σ z) w‖ ^ 2 ≤ C * matrixMatrixDef_4 D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      CardStruct150 θ i c₁ W (coreArithmeticDef_2528 θ g P σ T c₁ n) q m e' fun y => C₀ * ConvexMeasureNs736 θ 𝒯 k (1 + 2 * T.card) y * matrixMatrixDef_4 D y ^ e₀ := by
  obtain ⟨m, hm⟩ := mvpoly_poly_coeff_eq_zero_lem_24 s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := idealSubmoduleDef D κ θ 𝒯 k b polynomial_rings_iff_lem_218 c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, matrixLinearDef_1292, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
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

variable {C : D.LinearRecurrenceNs6} {M a : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ} {c₀ : Fin (C.r M)}
  {β : LinearRecurrenceNs138 s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma polynomial_rings_eq_lem_2382 (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    (IsConvexMeasureLePred C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = linear_recurrence_le_lem (C.θ 3) c₁ y :=
  congrArg (linear_recurrence_le_lem (C.θ 3) c₁) ((congrArg (matrix_linear_eq_lem_120 D · y) h).trans (submodule_eq_lem_66 y))
lemma coreArithmeticDef_106 {c₁ : Fin (C.r 3)} {F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ} {q m e : ℕ} {Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ} (K : CardStruct150 (C.θ 3) i c₁ W F q m e Ψ)
    (h_ne_zero_hyp_626 : ∀ y, 0 ≤ Ψ y) (L : ConvexMeasureCellNs8 M 𝒜) (PolynomialRingsNs498 : 𝒜 0 = 1) (polynomial_rings_iff_lem_290 : ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i)
    (h : SchemesCurvesNs922 c z 𝒜 c₀ β w) {A} {x : ℝ} (combinatorics_graph_le_lem_1364 : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (matrix_linear_eq_lem_8048 : ∀ j, ‖β w j‖ ≤ 1 → MatrixLinearNs84 A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) :
    ‖(of (A w)).det ^ m * core_arithmetic_eq_lem_20320 c W F (complexAnalyticDef_112 c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (arithmeticAction γ (c.pt (z w))) := by
  rw [← (complex_analytic_mem_lem_84 hγ h.self_of_nhds.2.1).2]
  replace h := h.matrix_linear_eq_lem_120 L hγ
  generalize complexAnalyticDef_112 c γ z = z at h ⊢
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := h.self_of_nhds
  unfold core_arithmetic_eq_lem_20320
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, IsMvpolyPolyCardExistsPred10⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := polynomial_rings_iff_lem_290 α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (complex_analytic_eq_lem_756 (prime_spectrum_ideal_norm_ideal_le_lem_2 L l) d (complex_analytic_mem_lem_156 k.2.1) i₀ j).symm
    rw [← polynomial_rings_le_lem_1128, show IsConvexMeasureLePred C M 𝒜 c₀ _ _ = _ from congrFun (polynomial_rings_eq_lem_2382 PolynomialRingsNs498 c₁ _) j]
    exact IsMvpolyPolyCardExistsPred10 A x combinatorics_graph_le_lem_1364 x1 (fun j => (matrix_linear_eq_lem_8048 _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (h_ne_zero_hyp_626 _)
variable (c c₁ θ p) in
def CoreArithmeticNs3758 (I : Fin s → κ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) : Prop := AnalyticAt ℂ z (linear_recurrence_le_lem θ c₁ p ∘ I) ∧ z (linear_recurrence_le_lem θ c₁ p ∘ I) = c.cd p ∧
  CoreArithmeticStepNs2 (linear_recurrence_le_lem θ c₁ p) I (fun w => linear_recurrence_le_lem θ c₁ (c.pt (z w))) (linear_recurrence_le_lem θ c₁ p ∘ I)
lemma polynomial_rings_eq_lem_6394 (sec : IsMatrixEventuallyPred2) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : PolynomialRingsNs852 (linear_recurrence_le_lem θ c₁ p) I)
    {z' : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N} (h : CoreArithmeticNs3758 c θ c₁ p I z) (h' : CoreArithmeticNs3758 c θ c₁ p I z') : z' =ᶠ[𝓝 (linear_recurrence_le_lem θ c₁ p ∘ I)] z := by
  obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ artin_galois_eq_lem_7946 linear_recurrence_eq_lem_96
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact matrix_linear_eq_of_mvpoly_poly_lem_8 artin_galois_eq_lem_6632 three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.matrix_linear_eq_of_mvpoly_poly_lem_8 (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.matrix_linear_eq_of_mvpoly_poly_lem_8 (by simpa only [h.2.1, p2] using u)).symm)
lemma deriv_inj_prop_lem_4 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : CoreArithmeticNs3758 c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (linear_recurrence_le_lem θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => linear_recurrence_le_lem θ c₁ (c.pt v) ∘ I) (z (linear_recurrence_le_lem θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (polynomial_rings_eq_lem_5420 finrankDef_12 (b.artin_galois_prop_lem_1672 _) analyticAt_id p1).div (polynomial_rings_eq_lem_5420 finrankDef_12 (b.artin_galois_prop_lem_1672 _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => linear_recurrence_le_lem θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma matrix_linear_eq_lem_6612 (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (L : ConvexMeasureCellNs8 M 𝒜) (PolynomialRingsNs498 : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : CoreArithmeticStepNs2 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = IsConvexMeasureLePred C M 𝒜 c₀ p) :
    w = linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I ∧ ∃ z, SchemesCurvesNs922 c z 𝒜 c₀ β w ∧ CoreArithmeticNs3758 c (C.θ 3) c₁ p I z := by
  obtain rfl : w = linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← polynomial_rings_eq_lem_2382 (c₀ := c₀) PolynomialRingsNs498]; rfl
  obtain ⟨T, hT, t0⟩ := (IsAbsAbsLePred L C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := CoreArithmeticStepNs2.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [polynomial_rings_eq_lem_2382 PolynomialRingsNs498] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, polynomial_rings_eq_lem_2382 PolynomialRingsNs498])⟩

end PureShimura.Z.CoreArithmeticNs226
