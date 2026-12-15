import Proofs.CoreArithmetic.ConvexMeasureNs670Small

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Metric Filter Topology Set

def IsFinrankSubmoduleAbsExistsPred8 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε

theorem matrix_eq_lem_724 {m : ℕ} {w : Fin m → ℂ} (hw : w ∈ ball 0 2) (j : Fin m) {t : ℂ} (ht : t ∈ ball 0 2) :
    Function.update w j t ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff two_pos] at *
  intro k
  by_cases h : k = j
  · subst h; simpa using ht
  · simpa [h] using hw k

namespace IsMultiplicativeSpectrumPoint
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : IsMultiplicativeSpectrumPoint G X e d)

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)) (β : ℝ), 0 < β ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ β * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ β ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have artin_galois_eq_of_matrix_lem : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, ∑ i, S.B i (b i) = a := fun a => let ⟨b₀, b₁, h⟩ := S.artin_galois_eq_of_matrix_lem a
    ⟨(piFinTwoEquiv fun i => Fin (d i) → ℂ).symm (b₀, b₁), by simpa [Fin.sum_univ_two] using h⟩
  choose b hb using artin_galois_eq_of_matrix_lem
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have s0 : 0 ≤ ∑ j, ‖b' j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, ‖T‖ + ∑ j, ‖b' j‖ + 1,
    by positivity, fun a => ⟨?_, ?_⟩, fun w => (T.le_opNorm w).trans (by gcongr; linarith), fun j => ⟨?_, ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, ← Finset.smul_sum, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · linarith [Finset.single_le_sum (f := fun j => ‖b' j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j), norm_nonneg T]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

variable [ContinuousMul G] {η R : ℝ}
theorem core_arithmetic_exists_lem_544 {V : Set G} (IsFinrankNeZeroPred10 : IsOpen V) (PolynomialRingsNs1990 : 1 ∈ V) : ∃ δ > 0, ∀ p, S.q S.y p ≤ δ → ∃ g ∈ V, g • S.y = p := by
  obtain ⟨δ, δ0, h⟩ := S.coeffSumDef_2 (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => IsFinrankNeZeroPred10.preimage (continuous_mul_const κ)) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) (x := g⁻¹) (inv_smul_eq_iff.2 hg.symm) (by simpa using PolynomialRingsNs1990)
  refine ⟨δ, δ0, fun p hp => ?_⟩
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨κ, (hκ : _ = _), h'⟩ := mem_iUnion₂.1 (h g hp)
  exact ⟨g * κ, h', by rw [mul_smul, hκ]⟩

theorem core_arithmetic_eq_lem_236 (ap : IsFinrankSubmoduleAbsExistsPred8) (hη : 0 < η) (hR : 0 < R) : ∃ R', ∀ ε > 0, ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
    ∀ Ω (ι : Type) s L MatrixLinearNs718 (f : ι → X → ℂ), S.CoreArithmeticNs632 Ω η (τ ^ 2) s L MatrixLinearNs718 f → (∀ x, S.q S.y x ≤ 1 → x ∈ Ω) →
    (∀ a, ∀ x ∈ L a, S.q S.y x ≤ R' * τ → ‖f a x‖ ≤ 1) → ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧
      ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - φ (S.A z)‖ ≤ ε := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  obtain ⟨m, i, b, T, T', β, h_ne_zero_hyp_1158, hT, matrix_linear_mem_lem_2576, hb⟩ := S.matrix_linear_prop_of_mvpoly_poly_lem_16
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, hρ⟩ := S.polynomial_rings_eq_lem_5700
  obtain ⟨B, hB⟩ : ∃ B, B = S.c * R * (β * 2) := ⟨_, rfl⟩
  have constantZero : 0 < B := by rw [hB]; positivity
  refine ⟨S.c * (B + 2 * S.c), fun ε hε => ?_⟩
  obtain ⟨δ₁, d1, hap⟩ := ap m (ε / 2) (by positivity)
  obtain ⟨δ, d0, h_deriv_hyp_4, ho⟩ := S.IsSubmoduleAbsExistsPred20 hη (lt_min d1 (half_pos hε))
  obtain ⟨V, IsFinrankNeZeroPred10, PolynomialRingsNs1990, hV⟩ := split (hρ (δ / 2 / B) (by positivity))
  obtain ⟨r₀, abelianHeightsDef_526, hr⟩ := S.nb.mem_iff.1 (IsFinrankNeZeroPred10.mem_nhds PolynomialRingsNs1990)
  obtain ⟨δ₂, d2, hs⟩ := S.core_arithmetic_exists_lem_544 IsFinrankNeZeroPred10 PolynomialRingsNs1990
  refine ⟨δ, d0, h_deriv_hyp_4, ?_⟩
  filter_upwards [ho, small B d2, small B IsCoreArithmeticExistsPred468, small 1 one_pos, small 1 abelianHeightsDef_526, small (S.c * S.c) (half_pos d0),
    small (S.c * B) one_pos, small (S.c * R) one_pos, self_mem_nhdsWithin] with τ ho t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684 (t0 : 0 < τ)
    Ω ι s L MatrixLinearNs718 f W h_step_hyp_61992 hf
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have linear_recurrence_eq_lem_476 : 0 < ‖κ‖ := by rw [hκ]; positivity
  have polynomial_rings_eq_lem_418 : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h linear_recurrence_eq_lem_476.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ polynomial_rings_eq_lem_418 _ ((matrix_linear_mem_lem_2576 w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.norm_le_lem_1006 h).trans n⟩
  have core_arithmetic_eq_lem_15176 : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ min δ₁ (ε / 2)) :=
    fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have combinatoricsGraphDef_40 : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.core_arithmetic_eq_lem_856 _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, combinatoricsGraphDef_40 a x hx (hq.trans (by gcongr; linarith)), fun _ a' x' hx' hq' =>
        ho Ω ι s L MatrixLinearNs718 f W z (h_step_hyp_61992 z (by linarith)) combinatoricsGraphDef_40 a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using core_arithmetic_eq_lem_15176
  obtain ⟨Φ, hΦ, h_step_hyp_48670⟩ := hap (fun w => val (S.χ (κ • T w))) (fun w => v1 _) fun w hw j => by
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hp _ (matrix_eq_lem_724 hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := hs _ (complexAnalyticDef_38.trans t1.le)
    obtain ⟨a, polynomialRingsDef_692, u, hu, fa⟩ := W.den g (h_step_hyp_61992 _ (by rw [e]; linarith)) (i j)
    have mv := hV g hg u (hr (S.nm (by nlinarith) hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact polynomial_rings_eq_lem_418 _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) h_ne_zero_hyp_1158.le)
    have coreArithmeticDef_2492 : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.artin_galois_prop_lem_1672 a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball h_step_hyp_18308 (coreArithmeticDef_2492 t ht), fun t ht => ?_⟩
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := mv _ (coreArithmeticDef_2492 t ht)
    obtain ⟨p1, p2⟩ := hp _ (matrix_eq_lem_724 hw j ht)
    rw [norm_sub_rev]
    refine (v2 _ p2 a _ ((W.fr a _ fa _).2 (by
      rw [polynomialRingsDef_692]; exact (S.norm_le_fld_4 _ _ (ball_subset_ball h_step_hyp_18308 (coreArithmeticDef_2492 t ht))).1)) ?_).trans (min_le_left _ _)
    have abelian_heights_eq_lem_2914 := log_sum_prod_exists_lem 0 (mem_ball_self IsCoreArithmeticExistsPred468)
    have val_fld_1812 := S.IsSumZmodLePred8 (mv 0 (mem_ball_self IsCoreArithmeticExistsPred468)).1 (z := g • S.y) (by rw [e]; nlinarith)
    have val_fld_5106 := S.convex_measure_exists_lem_6 (sq_nonneg τ) hu
    rw [S.polynomial_rings_eq_lem_1186] at abelian_heights_eq_lem_2914 val_fld_1812
    rw [sub_zero] at abelian_heights_eq_lem_2914
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.sumDef_142, S.qs], e, (S.norm_le_fld_2 _ abelianHeightsDef_260).1] at val_fld_1812
    have val_fld_2816 : δ / 2 / B * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by field_simp))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.core_arithmetic_eq_lem_90 m1).2]
    refine ((S.norm_le_fld_2 _ p1).2 _ (S.core_arithmetic_eq_lem_90 m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le abelian_heights_eq_lem_2914 val_fld_1812).trans (by nlinarith [mul_le_mul_of_nonneg_left val_fld_5106 c0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by nlinarith
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 linear_recurrence_eq_lem_476), (hT _).1, (S.core_arithmetic_eq_lem_90 (h.trans matrix_linear_eq_lem_1684)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ linear_recurrence_eq_lem_476, hκ]
    exact ((hT _).2.trans (S.norm_le_lem_1164 (h.trans matrix_linear_eq_lem_1684))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hw z hz
  have u1 := h_step_hyp_48670 _ abelianHeightsDef_260
  have core_arithmetic_eq_lem_20322 := (hp _ (ball_subset_ball one_le_two abelianHeightsDef_260)).2
  rw [complexAnalyticDef_38] at u1 core_arithmetic_eq_lem_20322
  linarith [(v2 z core_arithmetic_eq_lem_20322 a x hx hq).trans (min_le_right _ _), norm_sub_le_norm_sub_add_norm_sub (f a x) (val z)
    (Φ (κ⁻¹ • T' (S.A z)))]

structure MatrixLinearNs44 (j : G → X → ℂ) (w : X → ℝ) : Prop where
  mul : ∀ g g' x, j (g * g') x = j g (g' • x) * j g' x
  norm_sum_eq_lem_28 : ∀ g x, w (g • x) * ‖j g x‖ ^ 2 = w x
  polynomial_rings_lt_lem_158 : ∀ x, 0 < w x ∧ w x ≤ 1 ∧ 1 ≤ w x * Real.exp (S.c * S.q S.y x ^ 2)
  h1 : ∀ g, S.CoreArithmeticNs1670 (j g)
  h2 : ∀ g, DifferentiableOn ℂ (fun a => j g (S.χ a)) (ball 0 1)
variable {S} {j : G → X → ℂ} {w : X → ℝ}
omit [ContinuousMul G] in
theorem MatrixLinearNs44.matrix_linear_ne_zero_of_matrix_lem_2 (J : S.MatrixLinearNs44 j w) (g : G) (x : X) : j g x ≠ 0 := fun h => by
  have := J.norm_sum_eq_lem_28 g x
  rw [h] at this
  simpa [← this] using (J.polynomial_rings_lt_lem_158 x).1
omit [ContinuousMul G] in
theorem MatrixLinearNs44.cont_measurable_norm_eq_lem (J : S.MatrixLinearNs44 j w) {k : ℕ} {τ : ℝ} (hk : k * τ ^ 2 = 1) {x : X} (hx : S.q S.y x ≤ R * τ) {v : ℂ}
    (h : ‖v‖ ^ 2 * w x ^ k ≤ 1) : ‖v‖ ≤ Real.exp (S.c * R ^ 2) := by
  have c0 := S.coeff_eq_lem_2
  obtain ⟨polynomial_rings_lt_lem_158, -, complexAnalyticDef_38⟩ := J.polynomial_rings_lt_lem_158 x
  have h1 := one_le_pow₀ complexAnalyticDef_38 (n := k)
  rw [mul_pow, ← Real.exp_nat_mul] at h1
  have h2 : Real.exp (k * (S.c * S.q S.y x ^ 2)) ≤ Real.exp (S.c * R ^ 2) := Real.exp_le_exp.2 (by
    have := pow_le_pow_left₀ (S.q0 _ _) hx 2
    calc _ ≤ k * (S.c * (R * τ) ^ 2) := by gcongr
      _ = S.c * R ^ 2 * (k * τ ^ 2) := by ring
      _ = _ := by rw [hk, mul_one])
  have h3 := Real.one_le_exp (show 0 ≤ S.c * R ^ 2 by positivity)
  have h4 : ‖v‖ ^ 2 ≤ Real.exp (S.c * R ^ 2) := le_of_mul_le_mul_right (h.trans (h1.trans (by
    rw [mul_comm]; gcongr))) (pow_pos polynomial_rings_lt_lem_158 k)
  exact abs_le_of_sq_le_sq' (h4.trans (by nlinarith)) (by positivity) |>.2
omit [ContinuousMul G] in
theorem MatrixLinearNs44.IsMvpolyPolyCardExistsPred10 (J : S.MatrixLinearNs44 j w) {k : ℕ} {τ : ℝ} (hk : k * τ ^ 2 = 1) {x : X} (hx : S.q S.y x ≤ R * τ) {v : ℂ} {g : G}
    (h : ‖v‖ ^ 2 * w (g • x) ^ k ≤ 1) : ‖v / j g x ^ k‖ ≤ Real.exp (S.c * R ^ 2) := J.cont_measurable_norm_eq_lem hk hx (by
  have := norm_pos_iff.2 (J.matrix_linear_ne_zero_of_matrix_lem_2 g x)
  rw [← J.norm_sum_eq_lem_28 g x, norm_div, norm_pow]
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring)

theorem MatrixLinearNs44.fin (J : S.MatrixLinearNs44 j w) (ap : IsFinrankSubmoduleAbsExistsPred8) (hη : 0 < η) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ k : ℕ, k * τ ^ 2 = 1 → ∀ Ω (ι : Type) s L MatrixLinearNs718 (f : ι → X → ℂ), S.CoreArithmeticNs632 Ω η (τ ^ 2) s L MatrixLinearNs718 f →
    (∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) → ∀ h : G, (∀ x, S.q (h • S.y) x ≤ 1 → x ∈ Ω) →
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (h * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (h * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((h * g) • x) / j (h * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((h * g) • x) / j (h * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  obtain ⟨R', h⟩ := S.core_arithmetic_eq_lem_236 ap hη hR
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = Real.exp (S.c * R' ^ 2) := ⟨(Real.exp _ : ℝ), Complex.norm_of_nonneg (Real.exp_pos _).le⟩
  have M0 : 0 < ‖M‖ := hM ▸ Real.exp_pos _
  have MatrixLinearNs328 := norm_pos_iff.1 M0
  obtain ⟨δ', d0, -, h⟩ := h (ε / 2 / ‖M‖) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, N = Real.exp (S.c * (S.c * (R + 1)) ^ 2) := ⟨_, rfl⟩
  have MatrixLinearNs996 : 0 < N := hN ▸ Real.exp_pos _
  obtain ⟨δ, ⟨⟨d1, d2⟩, d3⟩, (core_arithmetic_le_lem_3474 : 0 < δ)⟩ := ((((small 1 d0).and (small S.c one_pos)).and
    (small (Real.exp S.c * (2 * N * S.c)) (half_pos hε))).and self_mem_nhdsWithin).exists
  refine ⟨δ, core_arithmetic_le_lem_3474, ?_⟩
  filter_upwards [h, small S.c core_arithmetic_le_lem_3474, small R one_pos, small 1 one_pos, self_mem_nhdsWithin] with τ h t1 t2 matrix_linear_le_lem_2088 (t0 : 0 < τ)
    k hk Ω ι s L MatrixLinearNs718 f W hf p h_step_hyp_61992
  obtain ⟨φ, hφ, h⟩ := h _ ι s _ _ _ (W.matrix_linear_eq_lem_120 p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.matrix_linear_ne_zero_of_matrix_lem_2 _ _)) MatrixLinearNs328)
    (fun x hx => h_step_hyp_61992 _ (by rwa [S.sumDef_142])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, div_le_one M0, hM]
      exact J.IsMvpolyPolyCardExistsPred10 hk hq (hf a _ hx)
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (h_step_hyp_61992 _ (by rw [mul_smul, S.sumDef_142]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.IsConvexMeasureExistsPred2 fa, (S.convex_measure_exists_lem_6 (sq_nonneg τ) hu).trans_lt (by nlinarith)⟩
  have convexMeasureDef_642 : S.c * S.q S.y x ≤ S.c * δ * τ := by nlinarith
  have l1 : S.c * δ * τ < τ := by nlinarith
  have sqrtNormIntegralDef : S.c * S.q S.y x < 1 := by linarith
  have mvpoly_poly_eq_lem_1986 : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.IsMvpolyPolyCardExistsPred10 (R := 1) hk (by nlinarith [S.q0 S.y x]) (hf a _ hx)
  refine ⟨mvpoly_poly_eq_lem_1986, ?_⟩
  have polynomial_rings_eq_lem_4406 := matrix_linear_eq_lem_2540 (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := N) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => hN ▸ J.cont_measurable_norm_eq_lem (x := g • S.χ a) hk ((S.core_arithmetic_eq_lem_856 _ (g • S.y) _ (by linarith)).trans (by
      have := (S.norm_le_lem_1006 (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.sumDef_142, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.norm_sum_eq_lem_28]
      exact pow_le_one₀ (J.polynomial_rings_lt_lem_158 _).1.le (J.polynomial_rings_lt_lem_158 _).2.1)) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.norm_le_lem_1164 sqrtNormIntegralDef]))
  rw [(S.core_arithmetic_eq_lem_90 sqrtNormIntegralDef).2, S.prop_fld_28, sub_zero, norm_sub_rev] at polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 : 2 * N / τ * ‖S.A x‖ ≤ 2 * N * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.norm_le_lem_1164 sqrtNormIntegralDef).trans convexMeasureDef_642) (by positivity)).trans (le_of_eq (by field_simp))
  have polynomial_rings_exists_lem_690 := h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.sumDef_142]; nlinarith)
  rw [le_div_iff₀ M0, ← norm_mul] at polynomial_rings_exists_lem_690
  have core_arithmetic_le_lem_4402 := mul_le_mul mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406.trans polynomial_rings_eq_lem_3516) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at core_arithmetic_le_lem_4402
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le core_arithmetic_le_lem_4402 polynomial_rings_exists_lem_690).trans (by linarith))
  have n1 := J.matrix_linear_ne_zero_of_matrix_lem_2 p (g • x)
  have polynomial_rings_not_lem_24 := J.matrix_linear_ne_zero_of_matrix_lem_2 g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end IsMultiplicativeSpectrumPoint
end PureShimura.ConvexMeasureNs670
