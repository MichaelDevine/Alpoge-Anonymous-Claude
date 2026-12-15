import Proofs.TensorLiouville.BTensorPower
import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.B
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372 (ex)
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)
open PureShimura.CombinatoricsGraphNs1064.Y (witt_subspace_eq_of_mvpoly_poly_lem mono combinatorics_graph_eq_zero_lem_30 core_arithmetic_eq_lem_9512 core_arithmetic_eq_lem_1408)
variable {D : PolynomialRingsNs280}

def MatrixLinearNs2450 (g : CoreArithmeticNs1920 D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ (φ = fun x => D.detDef_26 (g * IsAbsPropPred2 D γ) x.1) ∧ ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev MatrixLinearNs1568 (M : ℕ) (g : CoreArithmeticNs1920 D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, φ = fun x => D.detDef_26 (g * IsAbsPropPred2 D γ) x.1}
theorem abs_eq_lem_82 (γ δ : matrixLinearDef_768 D.n) : IsAbsPropPred2 D (γ * δ) = IsAbsPropPred2 D γ * IsAbsPropPred2 D δ := MatrixLinearNs642.B.matrix_eq_lem_940 γ δ
theorem combinatoricsGraphDef_342 : IsAbsPropPred2 D 1 = 1 := MatrixLinearNs642.B.matrix_eq_lem_1670

theorem sumDef_340 (cn : IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (matrix_linear_le_lem_2338 : IsCompactCardNormExistsPred) (M : ℕ) {g : CoreArithmeticNs1920 D.n ℂ} {C : ℝ} {c : ℕ} (h : MatrixLinearNs2450 g C c) :
    ∃ (ι : Type) (G : ι → CoreArithmeticNs1920 D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.detDef_26 (G i₁) y = D.detDef_26 g y ∧ ∀ i, D.detDef_26 (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.ArtinGaloisNs1316 M k (fun y => ∑' i, 1 / D.detDef_26 (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.detDef_26 (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : MatrixLinearNs1568 M g => φ.2
  have ia := fun δ (h : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.detDef_26 (g * IsAbsPropPred2 D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (core_arithmetic_mem_lem_812 (ia δ h)).1 y hy _ ((core_arithmetic_mem_lem_812 (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((core_arithmetic_mem_lem_812 (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * IsAbsPropPred2 D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.detDef_26 (g * IsAbsPropPred2 D 1) y = _
    rw [combinatoricsGraphDef_342, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.detDef_26 (g * IsAbsPropPred2 D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := matrix_linear_le_lem_2338 D _ (fun i => g * IsAbsPropPred2 D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, IsMatrixDetNeZeroPred8⟩ : ∃ r : ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, MatrixLinearNs1568 M g → MatrixLinearNs1568 M g, ∀ δ h i, ∀ x ∈ D.X,
      D.detDef_26 (g * IsAbsPropPred2 D (γ (r δ h i))) x = D.detDef_26 (g * IsAbsPropPred2 D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, IsMatrixDetNeZeroPred8 _ _ _ _ x.2, abs_eq_lem_82, ← mul_assoc, (co δ' h' _ x.2).2.1, IsMatrixDetNeZeroPred8 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← abs_eq_lem_82, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.detDef_26 (g * IsAbsPropPred2 D (γ i)) (arithmeticAction δ y) ^ k = D.detDef_26 (IsAbsPropPred2 D δ) y ^ k * ∑' i, 1 / D.detDef_26 (g * IsAbsPropPred2 D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.detDef_26 (g * IsAbsPropPred2 D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, IsMatrixDetNeZeroPred8 _ _ _ _ hy, abs_eq_lem_82, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (cn : IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (matrix_linear_le_lem_2338 : IsCompactCardNormExistsPred) (M : ℕ) {g : CoreArithmeticNs1920 D.n ℂ} {C : ℝ} {c : ℕ} (h : MatrixLinearNs2450 g C c)
    (a : D.MatrixLinearNs1498) (hg : ∀ z, D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (a.sumDef_266 z) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → IsPolynomialRingsEqPred490 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.SchemesCurvesNs116 (a.sumDef_266 fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.detDef_26 (D.e2 (a.sumDef_266 fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := sumDef_340 cn lv matrix_linear_le_lem_2338 M h
  choose p hp using fun i => witt_subspace_eq_of_mvpoly_poly_lem a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.detDef_26 (G i * D.e2 (a.sumDef_266 fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => convexMeasureDef_2 (p i)
  have co := fun z y t => (cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have IsMvpolyPolyCardExistsPred10 : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.detDef_26 (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.sumDef_266 fun _ => 0) = 0 by simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266], core_arithmetic_eq_lem_1408, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.detDef_26 (G i) x‖⁻¹ ^ k = ‖1 / D.detDef_26 (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.detDef_26 g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, PolynomialRingsNs280.detDef_26, PolynomialRingsNs280.detDef_26, ← mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem D.y₀), hg]
  obtain ⟨m, hm⟩ := tensorPower l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => IsMvpolyPolyCardExistsPred10 t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (IsMvpolyPolyCardExistsPred10 t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem core_arithmetic_eq_lem_3202 (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem sum_ne_zero_of_abs_lem (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) {M : ℕ} (M0 : 0 < M) (a : D.MatrixLinearNs1498) {x₀ : IsPolynomialRingsEqPred490 D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.ArtinGaloisNs1316 M k f) (convexMeasureDef_642 : l ≠ 0)
    (h : ∀ y : ℝ → IsPolynomialRingsEqPred490 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.SchemesCurvesNs116 (a.sumDef_266 fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.detDef_26 (D.e2 (a.sumDef_266 fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y →
      ‖l‖ / 2 * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, val_fld_3528, O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, -, H⟩ := coreArithmeticDef_1672 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, matrix_linear_eq_lem_6810, e, -⟩ := H k f hf
  have core_arithmetic_le_lem_1400 : D.co D.y₀ x₀ ∈ O := polynomial_rings_le_lem_1078 ⟨_, rfl, rfl⟩
  have matrix_linear_le_lem_368 := (matrix_linear_eq_lem_6810 (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), core_arithmetic_le_lem_1400⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have core_arithmetic_eq_lem_17194 : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((matrix_linear_le_lem_368.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (core_arithmetic_eq_lem_17194.congr fun t => by rw [core_arithmetic_eq_lem_3202]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx core_arithmetic_le_lem_1400 (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 val_fld_3528).trans_le ht) (hy t ht))
  have := matrix_linear_le_lem_368.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ convexMeasureDef_642))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := ((eventually_ge_atTop 0).and (core_arithmetic_eq_lem_17194.eventually (gt_mem_nhds abelianHeightsDef_526))).exists
  refine ⟨R, MatrixLinearNs1918, ?_⟩
  filter_upwards [(((ch D).1 _ mvpoly_poly_coeff_le_lem_62).1 x₀ hx).eventually (hB.and (matrix_linear_le_lem_2040.mem_nhds core_arithmetic_le_lem_1400)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 val_fld_3528).trans_le (MatrixLinearNs1918.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff abelianHeightsDef_526]
  exact fun j => (core_arithmetic_eq_lem_3202 M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (a : D.MatrixLinearNs1498) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.SchemesCurvesNs116 (a.sumDef_266 z') x x') :
    D.SchemesCurvesNs116 (a.sumDef_266 z) x' y ↔ D.SchemesCurvesNs116 (a.sumDef_266 (z + z')) x y := by
  have := core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z') t (y' := y) (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z)
  rwa [← (artinGaloisDef_260 D).2.1] at this

def shift (hc : IsClosed D.X) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (a : D.MatrixLinearNs1498) {R : ℝ} (MatrixLinearNs1918 : 0 ≤ R) {K : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.MatrixLinearNs1498 where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.SchemesCurvesNs116 (a.sumDef_266 fun _ => I * R) x y}
  matrix_linear_exists_lem_198 := ⟨by
    obtain ⟨B, hB⟩ := a.IsMvpolyPolyCardExistsPred10
    have c1 : Continuous (mvpoly_poly_eq_lem_10 : IsPolynomialRingsEqPred490 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.artinGaloisDef_152 := (MatrixLinearNs642.B.matrixDef_478 D.L ℂ).continuous_of_finiteDimensional.comp c1
    have matrix_linear_eq_lem_12938 : Continuous D.mvpoly_poly_coeff_ne_zero_lem := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have combinatoricsGraphDef_634 : Continuous fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => mvpoly_poly_eq_lem_10 p.2 - D.e2 (a.sumDef_266 fun _ => I * R) *ᵥ mvpoly_poly_eq_lem_10 p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((matrix_linear_eq_lem_12938.comp continuous_snd).matrix_mulVec combinatoricsGraphDef_634) combinatoricsGraphDef_634))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => MatrixLinearNs1918) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  polynomialRingsDef_124 := a.polynomialRingsDef_124
  pos := a.pos
  IsMvpolyPolyCardExistsPred10 := by
    obtain ⟨B, hB⟩ := a.IsMvpolyPolyCardExistsPred10
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have matrix_linear_le_lem_2088 := (comp artinGaloisDef_260 a (z := fun j => I * t j) (a.matrix_linear_exists_lem_198.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at matrix_linear_le_lem_2088
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) MatrixLinearNs1918) x (s hx) y matrix_linear_le_lem_2088) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem matrix_linear_prop_lem_1800 (hc : Lie.IsFinrankClosedConvexExistsPred) (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (lv : F.CanonicalHeights) (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (matrix_linear_le_lem_2338 : IsCompactCardNormExistsPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (sq : IsTensorLiouvilleEventuallyPred12)
    (matrix_linear_eq_lem_10440 : IsSumEventuallyPred) (norm_exists_lem_70 : IsCardNormExistsPred6) : IsTensorLiouvilleExistsPred30 := by
  intro D M P c U y₁ M0 c0 hU
  refine (SurjStruct4 {y | y ∈ D.submoduleAbsDef U y₁ ∧ D.PolynomialRingsNs6 P c y} {a : D.MatrixLinearNs1498 | a.K ⊆ D.submoduleAbsDef U y₁ ∧ (∀ j, submoduleDef_248 (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs112 a k f} PolynomialRingsNs280.MatrixLinearNs1498.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, h_mvpoly_poly_hyp_122, schemesCurvesDef_372, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := norm_exists_lem_70 D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, linear_recurrence_eq_lem_476, hf, convexMeasureDef_642, IsMatrixLinearExistsPred212⟩ := val artinGaloisDef_260 cn lv matrix_linear_le_lem_2338 M g2 a (fun z => by
    refine (congrArg (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [matrix_linear_prop_of_prime_lem_26, submoduleDef_248] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, MatrixLinearNs1918, norm_sum_eq_lem_28⟩ := sum_ne_zero_of_abs_lem ch artinGaloisDef_260 cn coreArithmeticDef_1672 M0 a hx hf convexMeasureDef_642 IsMatrixLinearExistsPred212
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using MatrixLinearNs1918) x hx
  have co := fun x hx y t => (cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a fun _ => I * R) x hx y t
  have ideal_zmod_eventually_lem : 0 < ‖D.detDef_26 (D.e2 (a.sumDef_266 fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have val_lt_lem_128 : ContinuousOn (D.detDef_26 (D.e2 (a.sumDef_266 fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((h_step_hyp_5834 D).2.1 (D.e2 (a.sumDef_266 fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ mvpoly_poly_coeff_le_lem_62).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (norm_sum_eq_lem_28.and ((val_lt_lem_128 x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self ideal_zmod_eventually_lem))))
  obtain ⟨-, -, -, -, ws, -⟩ := matrix_linear_eq_lem_10440 D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 artinGaloisDef_260 a MatrixLinearNs1918 (a.matrix_linear_exists_lem_198.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (h_mvpoly_poly_hyp_122 m.2) t, fun j => (hN j).1, k, f, linear_recurrence_eq_lem_476, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 convexMeasureDef_642)) (pow_pos (half_pos ideal_zmod_eventually_lem) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.SchemesCurvesNs116 (a.sumDef_266 z) x' y) => (?_ : _ * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ abelianHeightsDef_526)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.matrix_linear_exists_lem_198.2 m.2
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp artinGaloisDef_260 a (z := z) hX t).1 t'))
    rw [(artinGaloisDef_260 D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.sumDef_266 z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos ideal_zmod_eventually_lem).le polynomial_rings_not_lem_24.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 convexMeasureDef_642)).le
  · obtain ⟨x', t'⟩ := up x (a.matrix_linear_exists_lem_198.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp artinGaloisDef_260 a (z := fun j => I * (t j - R : ℝ)) (a.matrix_linear_exists_lem_198.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem mvpoly_poly_ne_zero_of_finrank_compact_lem (sq : IsTensorLiouvilleEventuallyPred12) : IsMvpolyPolyDerivExistsPred10 := fun D P c c0 =>
  (SurjStruct4 {y | D.PolynomialRingsNs6 P c y} Set.univ PolynomialRingsNs280.MatrixLinearNs1498.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.matrix_linear_mem_lem_2534⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end PureShimura.CombinatoricsGraphNs1064.B
