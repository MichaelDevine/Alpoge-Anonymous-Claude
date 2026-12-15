import Proofs.ConvexMeasure.ConvexMeasureNs670MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Metric Filter Topology Set

theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a * τ < b :=
  ((continuous_const_mul a).continuousAt.eventually_lt continuousAt_const (by simpa using hb)).filter_mono nhdsWithin_le_nhds

namespace IsMultiplicativeSpectrumPoint
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : IsMultiplicativeSpectrumPoint G X e d)

def CoreArithmeticNs1670 (f : X → ℂ) : Prop := ∀ (g : G) i, DifferentiableOn ℂ (fun a => f (g • S.ψ i a)) (ball 0 1)
structure CoreArithmeticNs632 (Ω : Set X) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (L : ι → Set X) (MatrixLinearNs718 : ι → G → Prop) (f : ι → X → ℂ) : Prop where
  fr : ∀ a h, MatrixLinearNs718 a h → ∀ x, h • x ∈ L a ↔ x ∈ S.Λ (s a)
  cls : ∀ a, ∀ x ∈ L a, ∃ h, h • S.y = x ∧ MatrixLinearNs718 a h
  den : ∀ h : G, h • S.y ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ u ∈ S.N r, MatrixLinearNs718 a (h * u)
  core_arithmetic_eq_lem_11764 : ∀ h : G, h • S.y ∈ Ω → ∀ a b, s a = 0 → s b = 1 → ∀ u ∈ S.N η, ∀ v ∈ S.N η, MatrixLinearNs718 a (h * u) → MatrixLinearNs718 b (h * v) →
    ∀ x ∈ L a ∩ L b, S.q (h • S.y) x ≤ η → ∃ x' ∈ L a ∩ L b, S.q x x' ≤ r ∧ f a x' = f b x'
  artin_galois_prop_lem_1672 : ∀ a, S.CoreArithmeticNs1670 (f a)

section
variable {S} {Ω : Set X} {η r : ℝ} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {MatrixLinearNs718 : ι → G → Prop} {f : ι → X → ℂ}
theorem CoreArithmeticNs1670.matrix_linear_eq_lem_120 {f : X → ℂ} (hf : S.CoreArithmeticNs1670 f) (h : G) : S.CoreArithmeticNs1670 fun x => f (h • x) := fun g i => by
  simpa only [mul_smul] using hf (h * g) i
theorem CoreArithmeticNs632.matrix_linear_eq_lem_120 (W : S.CoreArithmeticNs632 Ω η r s L MatrixLinearNs718 f) (h : G) {m : X → ℂ} (hm : S.CoreArithmeticNs1670 m) : S.CoreArithmeticNs632 {x | h • x ∈ Ω} η r s
    (fun a => {x | h • x ∈ L a}) (fun a g => MatrixLinearNs718 a (h * g)) fun a x => f a (h • x) * m x where
  fr a g hg x := by rw [← W.fr a _ hg, mul_smul]; rfl
  cls a x hx := by
    obtain ⟨g, e, hg⟩ := W.cls a _ hx
    exact ⟨h⁻¹ * g, by rw [mul_smul, e, inv_smul_smul], by rwa [mul_inv_cancel_left]⟩
  den g hg i := by simpa only [mul_assoc] using W.den (h * g) (by rwa [mul_smul]) i
  core_arithmetic_eq_lem_11764 g hg a b ha hb u hu v core_arithmetic_eq_lem_15176 fa fb x hx hq := by
    obtain ⟨z, hz, h1, h2⟩ := W.core_arithmetic_eq_lem_11764 (h * g) (by rwa [mul_smul]) a b ha hb u hu v core_arithmetic_eq_lem_15176 (by rwa [mul_assoc]) (by rwa [mul_assoc])
      (h • x) hx (by rwa [mul_smul, S.sumDef_142])
    obtain ⟨z, rfl⟩ : ∃ z', z = h • z' := ⟨h⁻¹ • z, by simp⟩
    exact ⟨z, hz, by rwa [S.sumDef_142] at h1, by rw [h2]⟩
  artin_galois_prop_lem_1672 a g i := (((W.artin_galois_prop_lem_1672 a).matrix_linear_eq_lem_120 h) g i).mul (hm g i)
theorem CoreArithmeticNs632.IsConvexMeasureExistsPred2 (W : S.CoreArithmeticNs632 Ω η r s L MatrixLinearNs718 f) {a : ι} {g : G} (h : MatrixLinearNs718 a g) : g • S.y ∈ L a := (W.fr a g h _).2 (S.convex_measure_eq_zero_lem_220 _)
theorem CoreArithmeticNs632.absDef_2 (W : S.CoreArithmeticNs632 Ω η r s L MatrixLinearNs718 f) {a : ι} {x z : X} {τ σ : ℝ} (hx : x ∈ L a) (hz : z ∈ L a) (t0 : 0 < τ) (t1 : τ ≤ 1)
    (s1 : σ < 1) (hb : ∀ w ∈ L a, S.q x w ≤ τ → ‖f a w‖ ≤ 1) (h : S.c * S.q x z ≤ σ * τ) : ‖f a z - f a x‖ ≤ 2 * σ := by
  obtain ⟨g, rfl, hg⟩ := W.cls a x hx
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  rw [S.sumDef_142] at h
  have l : σ * τ < τ := by nlinarith
  obtain ⟨b, hb', rfl⟩ := S.prop_fld_82 _ z ((W.fr a g hg z).1 hz) (by linarith)
  have n := (S.norm_le_fld_4 _ b hb').2.2.1.trans h
  have := matrix_linear_eq_lem_2540 ((W.artin_galois_prop_lem_1672 a g (s a)).mono (ball_subset_ball t1)) (M := 1) (z := b) (fun p hp => by
    obtain ⟨p1, -, -, matrix_linear_le_lem_512⟩ := S.norm_le_fld_4 _ p (ball_subset_ball t1 hp)
    exact hb _ ((W.fr a g hg _).2 p1) (by rw [S.sumDef_142]; exact matrix_linear_le_lem_512.trans (mem_ball_zero_iff.1 hp).le))
    (mem_ball_zero_iff.2 (n.trans_lt l))
  rw [S.polynomial_rings_eq_lem_1186, sub_zero] at this
  refine this.trans ((mul_le_mul_of_nonneg_left n (by positivity)).trans (le_of_eq ?_))
  field_simp
end

variable [ContinuousMul G] {η : ℝ}
omit S in
theorem split {O : Set G} (h : O ∈ 𝓝 1) : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ v ∈ V, ∀ w ∈ V, v * w ∈ O :=
  let ⟨V, h1, h2⟩ := exists_nhds_one_split h
  ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 h1, fun v a w b => h2 v (interior_subset a) w (interior_subset b)⟩

theorem complex_analytic_eq_lem_4 (hη : 0 < η) : ∃ C ≥ 1, ∃ N ≥ 0, ∃ ρ₀ > 0, ∀ r ρ : ℝ, 0 ≤ r → S.c * r ≤ ρ → ρ ≤ ρ₀ →
    ∀ Ω (ι : Type) s L MatrixLinearNs718 (f : ι → X → ℂ) (ε : ℝ), S.CoreArithmeticNs632 Ω η r s L MatrixLinearNs718 f → S.y ∈ Ω → 0 ≤ ε →
    (∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ C * ρ → S.q S.y z ≤ C * ρ → ‖f a z - f a x‖ ≤ ε) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ N * ε := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  obtain ⟨T, MatrixLinearNs2180, O, hO, hT⟩ := S.combinatorics_graph_exists_lem_98
  obtain ⟨V, IsFinrankNeZeroPred10, PolynomialRingsNs1990, hV⟩ := split (inter_mem hO (S.nb.mem_of_mem hη))
  obtain ⟨r₀, abelianHeightsDef_526, hr⟩ := S.nb.mem_iff.1 (IsFinrankNeZeroPred10.mem_nhds PolynomialRingsNs1990)
  have op : ∀ κ : G, IsOpen {g | κ⁻¹ * g ∈ V} := fun κ => IsFinrankNeZeroPred10.preimage (continuous_const_mul _)
  obtain ⟨δ, δ0, hδ⟩ := S.coeffSumDef_2 (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => op κ) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) hg (by simpa using PolynomialRingsNs1990)
  have IsTensorLiouvilleLePred : IsCompact {g : G | g • S.y = S.y} := S.cp.of_isClosed_subset (by
    simpa only [S.matrixLinearDef_906] using isClosed_le S.qc (continuous_const (y := 0))) fun g (hg : _ = _) => by simp [hg, S.primeDef]
  obtain ⟨N, MatrixLinearNs996, hN⟩ := log_card_sum_le_lem IsTensorLiouvilleLePred S.cn (one_smul G S.y) (fun κ => {g | κ⁻¹ * g ∈ V}) fun κ _ =>
    (op κ).mem_nhds (by simpa using PolynomialRingsNs1990)
  have C1 : 1 ≤ S.c * (2 * T + 1) := by nlinarith [mul_pos c0 MatrixLinearNs2180]
  refine ⟨_, C1, 8 + 8 * N, by positivity, min δ (min r₀ (min 1 η / (2 * T))), by positivity,
    fun r ρ h0 h1 h2 Ω ι s L MatrixLinearNs718 f ε W hy e0 ho => ?_⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity), le_min_iff] at h2
  obtain ⟨h2, h3, h4, h5⟩ := h2
  have core_arithmetic_eq_lem_23628 : r ≤ ρ := by nlinarith
  have h7 : ρ ≤ S.c * (2 * T + 1) * ρ := by nlinarith
  have h_step_hyp_17590 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.sumDef_142 κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ O ∩ S.N η ∧ MatrixLinearNs718 a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨⟨a1, a2⟩, a3, polynomial_rings_le_lem_1128⟩ ⟨⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ polynomialRingsDef_692 artin_galois_le_lem_2234 => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ mvpoly_poly_eq_lem_1986
    simp only [mul_smul, smul_left_cancel_iff, h_step_hyp_17590 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' : S.q S.y (g • x) ≤ ρ * (2 * T) := by nlinarith
    obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, complexAnalyticDef_128, complexAnalyticDef_66⟩ := W.core_arithmetic_eq_lem_11764 κ (hκ.symm ▸ hy) a b polynomialRingsDef_692 artin_galois_le_lem_2234 _ a2 _ polynomial_rings_eq_lem_4406 (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (polynomialRingsDef_692 ▸ hx), e ▸ (W.fr b g' polynomial_rings_eq_lem_3516 z).2 (artin_galois_le_lem_2234 ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_le_hyp_11112 : S.q S.y w ≤ S.c * (2 * T + 1) * ρ := (S.core_arithmetic_eq_lem_856 _ (g • x) _ (by linarith)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w abelianHeightsDef_260 _ (W.IsConvexMeasureExistsPred2 a3) h_le_hyp_11112 (polynomial_rings_le_lem_1128.trans h7)
    have core_arithmetic_eq_lem_20322 := ho b _ (W.IsConvexMeasureExistsPred2 polynomial_rings_eq_lem_3516) w complexAnalyticDef_38 (polynomial_rings_exists_lem_690.trans h7) h_le_hyp_11112
    rw [← complexAnalyticDef_66] at core_arithmetic_eq_lem_20322
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ V → P κ a g := fun p hp i => by
    obtain ⟨a, polynomialRingsDef_692, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, polynomialRingsDef_692, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (hr (S.nm (core_arithmetic_eq_lem_23628.trans h3) hu)), fa, by
      rw [mul_smul, h_step_hyp_17590 p hp]; exact (S.convex_measure_exists_lem_6 h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with polynomialRingsDef_692 | polynomialRingsDef_692 <;> rcases two (s b) with artin_galois_le_lem_2234 | artin_galois_le_lem_2234
    · obtain ⟨o, u, matrix_linear_le_lem_1054, h⟩ := H0 κ hκ 1
      have h := h κ (by simpa using PolynomialRingsNs1990)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h polynomialRingsDef_692 matrix_linear_le_lem_1054,
        H1 κ hκ _ _ _ _ hb h artin_galois_le_lem_2234 matrix_linear_le_lem_1054, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb polynomialRingsDef_692 artin_galois_le_lem_2234]
    · linarith [H1 κ hκ _ _ _ _ hb ha artin_galois_le_lem_2234 polynomialRingsDef_692, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, matrix_linear_le_lem_1054, h⟩ := H0 κ hκ 0
      have h := h κ (by simpa using PolynomialRingsNs1990)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha matrix_linear_le_lem_1054 polynomialRingsDef_692,
        H1 κ hκ _ _ _ _ h hb matrix_linear_le_lem_1054 artin_galois_le_lem_2234, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  haveI : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have MatrixLinearNs1458 : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨κ, hκ, h⟩ := mem_iUnion₂.1 (hδ g (hq.trans h2))
    have u1 := H2 κ hκ a g _ _ ⟨mul_one (κ⁻¹ * g) ▸ hV _ h _ PolynomialRingsNs1990, hg, hq⟩ (hu κ hκ κ (by simpa using PolynomialRingsNs1990))
    have core_arithmetic_eq_lem_20322 := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (by positivity) (fun κ hκ p hp =>
      H2 κ hκ _ _ _ _ (hu p hp.1 κ hp.2) (hu κ hκ κ (by simpa using PolynomialRingsNs1990))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), MatrixLinearNs1458 a x hx witt_subspace_eq_lem_336, MatrixLinearNs1458 b z hz core_arithmetic_exists_lem_182,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem IsSubmoduleAbsExistsPred20 (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ Ω (ι : Type) s L MatrixLinearNs718 (f : ι → X → ℂ),
    S.CoreArithmeticNs632 Ω η (τ ^ 2) s L MatrixLinearNs718 f → ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ ε := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  obtain ⟨C, C1, N, MatrixLinearNs996, ρ₀, IsCoreArithmeticExistsPred468, h⟩ := S.complex_analytic_eq_lem_4 hη
  obtain ⟨σ, s0, s1, s2⟩ : ∃ σ > 0, σ < 1 ∧ N * (2 * σ) ≤ ε := by
    obtain ⟨σ, ⟨a, b⟩, c⟩ := (((small 1 one_pos).and (small (N * 2) hε)).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, by linarith, by linarith⟩
  obtain ⟨δ, ⟨d1, d2⟩, (d0 : 0 < δ)⟩ := (((small C one_pos).and (small (S.c * (S.c * (2 * C))) s0)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, d0, by nlinarith, ?_⟩
  filter_upwards [small S.c d0, small δ IsCoreArithmeticExistsPred468, small 1 one_pos, self_mem_nhdsWithin] with τ t1 t2 matrix_linear_le_lem_2088 (t0 : 0 < τ) Ω ι s L MatrixLinearNs718 f W
    p hp hb a b x hx z hz witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : C * (δ * τ) ≤ τ := by nlinarith
  have := h _ (δ * τ) (sq_nonneg τ) (by nlinarith) t2.le _ _ _ _ _ _ (2 * σ) (W.matrix_linear_eq_lem_120 g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 => by
      simp only [Pi.one_apply, mul_one]
      refine W.absDef_2 hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.core_arithmetic_eq_lem_856 _ (g • x) _ (by rw [S.sumDef_142]; linarith)).trans ?_)) ?_
      · rw [S.sumDef_142]; nlinarith
      · have := S.core_arithmetic_eq_lem_856 x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        have u : S.q x z ≤ S.c * (2 * C) * (δ * τ) := by nlinarith
        rw [S.sumDef_142]
        nlinarith [mul_le_mul_of_nonneg_left u c0.le]) a b x hx z hz (S.sumDef_142 g _ _ ▸ witt_subspace_eq_lem_336) (S.sumDef_142 g _ _ ▸ core_arithmetic_exists_lem_182)
  simpa using this.trans s2
end IsMultiplicativeSpectrumPoint
end PureShimura.ConvexMeasureNs670
