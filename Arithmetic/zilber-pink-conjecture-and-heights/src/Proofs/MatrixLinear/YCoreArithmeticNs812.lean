import Proofs.CoreArithmetic.YCoreArithmeticEqPart6
import Proofs.ComplexAnalytic.CombinatoricsGraphNs1064DerivEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.Y
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372 (ex)
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)

structure CoreArithmeticNs812 (D : PolynomialRingsNs280) (M : ℕ) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (N : ℕ) where
  K : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  G : Set (Fin N → ℂ)
  π : (Fin N → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ
  l : (Fin N → ℂ) → ℂ
  k : ℕ
  f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ
  ε : ℝ
  top : IsCompact K ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ closure G ∧ ∀ p ∈ G, l p ≠ 0 ∧ π p ∈ S
  ext : ∀ k f, D.ArtinGaloisNs1316 M k f → ∃ F, AnalyticOnNhd ℂ F O ∧ (∀ p ∈ G, F p = l p ^ k * f (π p)) ∧ (MatrixLinearNs2538 D k f → ∀ p ∈ O \ G, F p = 0)
  low : 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ 0 < ε ∧ ∀ p ∈ K ∩ G, ε ≤ ‖l p ^ k * f (π p)‖
variable {D : PolynomialRingsNs280} {M N : ℕ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
def CoreArithmeticNs812.CoreArithmeticNs1474 (c : CoreArithmeticNs812 D M S N) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ p ∈ c.K ∩ c.G, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k f, D.ArtinGaloisNs1316 M k f → f x = μ ^ k * f (c.π p)

theorem core_arithmetic_eq_lem_236 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (IsNormAbsLtPred : PureShimura.N.IsAbsExistsPred366) (matrix_linear_eq_lem_10440 : IsSumEventuallyPred) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (M0 : 0 < M) (a : D.MatrixLinearNs1498) {U x₀}
    (h : D.ArtinGaloisNs1668 U x₀) (hN : ∀ j, submoduleDef_248 (a.N j) ∈ U) {k₀ f₀} (linear_recurrence_eq_lem_476 : 0 < k₀) (hf : D.ArtinGaloisNs1316 M k₀ f₀) (lw : AbelianHeightsNs112 a k₀ f₀)
    (e1 : D.submoduleAbsDef U x₀ = S) (e2 : D.finrankDef_12 U x₀ = N) : ∃ c : CoreArithmeticNs812 D M S N, ∀ᶠ x in 𝓝[S] x₀, x ∈ a.K → ∀ z y,
      (∀ j, 0 ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y → c.CoreArithmeticNs1474 y := by
  obtain ⟨k, ξ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_eq_lem_10440 D a U x₀ h hN
  subst e1
  obtain rfl := s1.trans e2
  have hx := h.1
  obtain ⟨η, val_fld_3528, O, h_step_hyp_61580, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := coreArithmeticDef_1672 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  have sl : ∀ s : Fin k → ℂ, ∑ i, s i • ξ i ∈ D.slice U x₀ := fun s => sum_mem fun i _ => Submodule.smul_mem _ _ (s2 i)
  have pp : ∀ s : Fin k → ℂ, D.pm x₀ *ᵥ ∑ i, s i • ξ i = ∑ i, s i • ξ i := fun s => by
    obtain ⟨v, e⟩ := (sl s).2
    rw [← e, mulVecLin_apply, mulVec_mulVec]; exact congrArg (· *ᵥ v) (PureShimura.N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_696 (PureShimura.N.CoreArithmeticNs322.convexMeasureDef_696 hx))
  have ga : ∀ s : Fin k → ℂ, MatrixLinearNs34 D (D.e2 (∑ i, s i • ξ i)) := fun s => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ hx).2.1 _ (pp s))
  have t0 : IsTensorLiouvilleMemPred2 D (D.e2 (∑ i, (0 : Fin k → ℂ) i • ξ i)) x₀ x₀ := ⟨hx, by simp [core_arithmetic_eq_lem_1408]⟩
  obtain ⟨-, -, log_sum_prod_exists_lem⟩ := polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred hx (MatrixLinearNs2564.e2 (D := D) (MatrixLinearNs2564.artin_galois_eq_lem_88 (core_arithmetic_iff_lem_476.2 (analyticAt_id (z := 0))) ξ)) ga t0
  obtain ⟨xs, hxs⟩ : ∃ xs : (Fin k → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ, ∀ s, IsCombinatoricsGraphExistsPred x₀ (D.e2 (∑ i, s i • ξ i)) = xs s := ⟨_, fun _ => rfl⟩
  simp only [id, hxs] at log_sum_prod_exists_lem
  have abelian_heights_eq_lem_2914 : ∀ᶠ s in 𝓝 0, xs s ∈ D.submoduleAbsDef U x₀ ∧ IsTensorLiouvilleMemPred2 D (D.e2 (∑ i, s i • ξ i)) x₀ (xs s) :=
    ((tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (f := fun s : Fin k → ℂ => ∑ i, s i • ξ i) (by fun_prop) 0 _
      (by simp [mvpoly_poly_supp_eq_zero_lem_18]), Eventually.of_forall pp⟩).eventually
        ((((ch D).1 _ hx).2 _ hx).2.2.2 _ self_mem_nhdsWithin)).mono fun s ⟨x, m, e⟩ => by
      have t : IsTensorLiouvilleMemPred2 D (D.e2 (∑ i, s i • ξ i)) x₀ x := e ▸ (((ch D).1 _ hx).2 _ m).2.1
      rw [← hxs, card_exists_lem_116 artinGaloisDef_260 hx (ga s) t]
      exact ⟨((core_arithmetic_le_lem_6338 D U x₀ h).2.2.2.2.2.1 x m).2 (e ▸ sl s), t⟩
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := eventually_nhds_iff_ball.1 (abelian_heights_eq_lem_2914.and (log_sum_prod_exists_lem.eventually_analyticAt.and (log_sum_prod_exists_lem.continuousAt.eventually_mem
    (h_step_hyp_61580.mem_nhds (x1 ⟨_, rfl, by rw [← hxs, card_exists_lem_116 artinGaloisDef_260 hx (ga 0) t0]⟩)))))
  have h_step_hyp_18308 : Real.exp (Real.pi * (η / 2) / M) < Real.exp (Real.pi * η / M) := by
    have := Real.pi_pos
    gcongr; linarith
  have matrix_linear_eq_zero_lem_828 : 1 ≤ Real.exp (Real.pi * (η / 2) / M) := Real.one_le_exp (by positivity)
  have h_eq_hyp_3224 := fun q => convex_measure_eq_lem_6448 M0 (m := a.m) (η := η) (q := q)
  have IsCoreArithmeticExistsPred468 := Real.exp_pos (Real.pi * η / M)
  generalize Real.exp (Real.pi * η / M) = ρ at core_arithmetic_le_lem_5916 h_step_hyp_18308 h_eq_hyp_3224 IsCoreArithmeticExistsPred468
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = δ * ρ := ⟨r / ρ, by positivity, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (a.m + k) → ℂ) → Fin a.m → ℂ, q = fun (p : Fin (a.m + k) → ℂ) j => p (Fin.castAdd k j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = fun (p : Fin (a.m + k) → ℂ) (j : Fin k) => (δ : ℂ) * p (Fin.natAdd a.m j) := ⟨_, rfl⟩
  have sumProdDef_16 : ∀ p ∈ ball 0 ρ, q p ∈ ball 0 ρ := fun p m => mem_ball_zero_iff.2 ((pi_norm_lt_iff IsCoreArithmeticExistsPred468).2 fun j =>
    hq ▸ (norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m))
  have bs := fun p (m : p ∈ ball 0 ρ) => hr (s p) (mem_ball_zero_iff.2 ((pi_norm_lt_iff abelianHeightsDef_526).2 fun j => by
    rw [hs, norm_mul, norm_real, Real.norm_of_nonneg δ0.le]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m)) δ0))
  have tr := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) => combinatorics_graph_eq_lem_30 (core_arithmetic_le_lem_5742 _ (bs p m.1).1.1.1 (bs p m.1).2.2
    (fun j => matrixLinearDef_900 M (q p j)) fun j => h_eq_hyp_3224 _ (sumProdDef_16 p m.1) (m.2 j))
  have ne := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) =>
    ((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) _ (bs p m.1).1.1.1 _ (tr p m)).1
  have pj : ∀ i p, AnalyticAt ℂ (fun p : Fin (a.m + k) → ℂ => p i) p := fun i p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have artin_galois_le_lem_2152 : ∀ p, AnalyticAt ℂ q p := fun p => hq ▸ analyticAt_pi_iff.2 fun j => pj _ p
  have as : ∀ p, AnalyticAt ℂ s p := fun p => hs ▸ analyticAt_pi_iff.2 fun j => analyticAt_const.mul (pj _ p)
  have ex' : ∀ k f, D.ArtinGaloisNs1316 M k f → ∃ F, (AnalyticOnNhd ℂ F (ball 0 ρ) ∧ (∀ p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p =
      (D.detDef_26 (D.e2 (a.sumDef_266 fun j => matrixLinearDef_900 M (q p j))) (xs (s p)))⁻¹ ^ k * f (IsCombinatoricsGraphExistsPred (xs (s p)) (D.e2 (a.sumDef_266 fun j => matrixLinearDef_900 M (q p j))))) ∧
      (MatrixLinearNs2538 D k f → ∀ p ∈ ball 0 ρ \ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p = 0)) ∧ ∀ p ∈ ball 0 ρ, ∀ z y, (∀ j, -η < (z j).im) →
        (q p = fun j => ex (z j / (2 * M))) → D.SchemesCurvesNs116 (a.sumDef_266 z) (xs (s p)) y →
          F p * D.detDef_26 (D.e2 (a.sumDef_266 z)) (xs (s p)) ^ k = f y := fun k f hf => by
    obtain ⟨Θ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_le_lem_5916 k f hf
    refine ⟨Θ ∘ fun p => (q p, D.co D.y₀ (xs (s p))), ⟨fun p m => ?_, fun p m => ?_, fun c p m =>
      polynomial_rings_eq_lem_3516 c (q p, _) ⟨sumProdDef_16 p m.1, (bs p m.1).2.2⟩ (by_contra fun n => m.2 ⟨m.1, not_exists.1 n⟩)⟩, fun p m z y hz e t => ?_⟩
    · exact (mvpoly_poly_eq_lem_1986 _ (Set.mk_mem_prod (sumProdDef_16 p m) (bs p m).2.2)).comp_of_eq ((artin_galois_le_lem_2152 p).prod ((bs p m).2.1.comp (as p))) rfl
    · rw [Function.comp_apply, ← polynomial_rings_eq_lem_4406 _ (bs p m.1).1.1.1 (bs p m.1).2.2 (fun j => matrixLinearDef_900 M (q p j)) _
        (fun j => h_eq_hyp_3224 _ (sumProdDef_16 p m.1) (m.2 j)) (tr p m), inv_pow, mul_comm,
        mul_inv_cancel_right₀ (pow_ne_zero _ (ne p m))]
      simp only [complex_analytic_ne_zero_lem_22 M0 (m.2 _)]
    · rw [Function.comp_apply, e]; exact polynomial_rings_eq_lem_4406 _ (bs p m).1.1.1 (bs p m).2.2 z y hz t
  obtain ⟨F₀, ⟨f1, f2, -⟩, linear_recurrence_eq_lem_228⟩ := ex' _ _ hf
  obtain ⟨ε, ε0, lw⟩ := lw
  obtain ⟨B, b, constantZero, hB⟩ := norm_exists_lem_68 a cn
  have WittSubspaceNs1172 : 0 < (B * (1 + η) ^ b + 1) ^ k₀ := by positivity
  have IsCoreArithmeticLtPred24 := closedBall_subset_ball (x := (0 : Fin (a.m + k) → ℂ)) h_step_hyp_18308
  refine ⟨⟨closedBall 0 _ ∩ F₀ ⁻¹' {w | ε / (B * (1 + η) ^ b + 1) ^ k₀ ≤ ‖w‖}, _, _, _, _, k₀, f₀, _,
    ⟨(isCompact_closedBall _ _).of_isClosed_subset ((f1.continuousOn.mono IsCoreArithmeticLtPred24).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_le continuous_const continuous_norm)) Set.inter_subset_left, isOpen_ball,
      Set.inter_subset_left.trans IsCoreArithmeticLtPred24, fun p m => ?_, fun p m => ⟨inv_ne_zero (ne p m), witt_subspace_eq_lem_2272 _ _ _ (bs p m.1).1.1 (tr p m)⟩⟩,
    fun k f hf => (ex' k f hf).imp fun _ => And.left, linear_recurrence_eq_lem_476, hf, div_pos ε0 WittSubspaceNs1172, fun p m => f2 p m.2 ▸ m.1.2⟩, ?_⟩
  · have t := (mvpolyPolyDef_42 p 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (isOpen_ball.mem_nhds m), eventually_all.2 fun j => cont_eventually_lem_14 (p j)] with u a b
    exact ⟨a, fun j => by simpa [hq] using b _⟩
  filter_upwards [witt_subspace_eq_lem_3180 _ (ball_mem_nhds 0 (lt_min (half_pos val_fld_3528) δ0))] with x ⟨w, hw, t1⟩ schemesCurvesDef_372 z y hz t2
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  replace abelianHeightsDef_260 := (norm_fst_le w).trans_lt abelianHeightsDef_260
  have core_arithmetic_le_lem_4728 : ∀ j, -(η / 2) < ((z + w.1) j).im := fun j => by
    have := (abs_lt.1 (((abs_im_le_norm _).trans (norm_le_pi_norm w.1 j)).trans_lt abelianHeightsDef_260)).1
    rw [Pi.add_apply, add_im]; linarith [hz j]
  obtain ⟨p, hp⟩ : ∃ p, p = Fin.append (fun j => ex ((z + w.1) j / (2 * M))) fun j => w.2 j / δ := ⟨_, rfl⟩
  have p1 : q p = fun j => ex ((z + w.1) j / (2 * M)) := by simp only [hq, hp, Fin.append_left]
  have p2 : s p = w.2 := by simp only [hs, hp, Fin.append_right, mul_div_cancel₀ _ (ofReal_ne_zero.2 δ0.ne')]
  have core_arithmetic_ne_zero_lem_70 : p ∈ closedBall 0 (Real.exp (Real.pi * (η / 2) / M)) := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 (Fin.addCases (fun j => by
      rw [hp, Fin.append_left]; exact ((exp_norm_iff_lem M0 _).2 (core_arithmetic_le_lem_4728 j)).le) fun j => by
      rw [hp, Fin.append_right, norm_div, norm_real, Real.norm_of_nonneg δ0.le]
      exact (div_le_one_of_le₀ (((norm_le_pi_norm w.2 j).trans (norm_snd_le w)).trans complexAnalyticDef_38.le) δ0.le).trans matrix_linear_eq_zero_lem_828))
  have matrix_linear_le_lem_512 : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0} := ⟨IsCoreArithmeticLtPred24 core_arithmetic_ne_zero_lem_70, fun j => by rw [p1]; exact exp_ne_zero _⟩
  obtain ⟨⟨⟨coreArithmeticDef_942, -⟩, matrix_linear_le_lem_2088⟩, -⟩ := bs p matrix_linear_le_lem_512.1
  rw [← p2, ← core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (ga _) matrix_linear_le_lem_2088 (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _)] at t1
  have matrix_linear_lt_lem_352 : D.SchemesCurvesNs116 (a.sumDef_266 (z + w.1)) (xs (s p)) y := by
    have := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 coreArithmeticDef_942 (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) t1 (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z)).1 t2
    rwa [← (artinGaloisDef_260 D).2.1] at this
  have core_arithmetic_le_lem_2850 : ∀ j, -η < ((z + w.1) j).im := fun j => by linarith [core_arithmetic_le_lem_4728 j]
  refine ⟨p, ⟨⟨core_arithmetic_ne_zero_lem_70, (div_le_iff₀ WittSubspaceNs1172).2 ?_⟩, matrix_linear_le_lem_512⟩, _, mul_ne_zero (inv_ne_zero (ne p matrix_linear_le_lem_512))
    ((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) _ coreArithmeticDef_942 _ matrix_linear_lt_lem_352).1, fun k f hf => ?_⟩
  · have := lw x schemesCurvesDef_372 z y hz t2
    rw [← linear_recurrence_eq_lem_228 p matrix_linear_le_lem_512.1 _ y core_arithmetic_le_lem_2850 p1 matrix_linear_lt_lem_352, (artinGaloisDef_260 D).2.1, ((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) _ coreArithmeticDef_942 _ t1).2.1, norm_mul, norm_pow, norm_mul,
      mul_pow, mul_comm (_ ^ k₀), ← mul_assoc] at this
    refine (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 ((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) _ t1.1 _ t2).1) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ _ coreArithmeticDef_942).trans ?_) _) (norm_nonneg _))
    exact le_add_of_le_of_nonneg (by gcongr; linarith) zero_le_one
  · obtain ⟨F, ⟨-, g2, -⟩, coreArithmeticDef_2204⟩ := ex' k f hf
    rw [← coreArithmeticDef_2204 p matrix_linear_le_lem_512.1 _ y core_arithmetic_le_lem_2850 p1 matrix_linear_lt_lem_352, g2 p matrix_linear_le_lem_512, mul_pow, mul_right_comm]

def submoduleDef_252 (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (D : PolynomialRingsNs280) (M k : ℕ) : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) where
  carrier := {f | D.ArtinGaloisNs1316 M k f}
  add_mem' a b := (h_step_hyp_5834 D).1.elim fun 𝓜 h => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.add_apply, Pi.add_apply, a.2 γ g y m, b.2 γ g y m, mul_add]⟩
  zero_mem' := (h_step_hyp_5834 D).1.elim fun 𝓜 h => ⟨(h _).1 (zero_mem _), fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := (h_step_hyp_5834 D).1.elim fun 𝓜 h => ⟨(h _).1 (𝓜.smul_mem ((h _).2 a.1) c), fun γ g y m => by
    rw [Pi.smul_apply, Pi.smul_apply, a.2 γ g y m, mul_smul_comm]⟩
def core_arithmetic_eq_zero_lem_48 (D : PolynomialRingsNs280) (k : ℕ) : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) where
  carrier := {f | ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → MatrixLinearNs2538 D k (idealIdealDef D γ k f)}
  add_mem' a b γ g c x hx j y h := by
    simpa only [idealIdealDef, Pi.add_apply, add_div, add_zero] using (a γ g c x hx j y h).add (b γ g c x hx j y h)
  zero_mem' γ _ c x _ j y _ := by simpa only [idealIdealDef, Pi.zero_apply, zero_div] using tendsto_const_nhds
  smul_mem' r _ a γ g c x hx j y h := by
    simpa only [idealIdealDef, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using (a γ g c x hx j y h).const_mul r
theorem witt_subspace_eq_lem_688 (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) {k k' f f'} (a : D.ArtinGaloisNs1316 M k f) (b : D.ArtinGaloisNs1316 M k' f') : D.ArtinGaloisNs1316 M (k + k') (f * f') :=
  (h_step_hyp_5834 D).1.elim fun 𝓜 h => ⟨(h _).1 (mul_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.mul_apply, Pi.mul_apply, a.2 γ g y m, b.2 γ g y m, pow_add, mul_mul_mul_comm]⟩
theorem mvpoly_poly_weighted_homog_eq_lem_16 (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) {k f} (a : D.ArtinGaloisNs1316 M k f) (d : ℕ) : D.ArtinGaloisNs1316 M (k * d) (f ^ d) :=
  (h_step_hyp_5834 D).1.elim fun 𝓜 h => ⟨(h _).1 (pow_mem ((h _).2 a.1) d), fun γ g y m => by
    rw [Pi.pow_apply, Pi.pow_apply, a.2 γ g y m, mul_pow, pow_mul]⟩
theorem matrix_linear_eq_lem_10548 (cn : IsDiffAbsExistsPred) {k f} (h : f ∈ core_arithmetic_eq_zero_lem_48 D k) : MatrixLinearNs2538 D k f := fun a x hx j y hy => by
  have i : IsMatrixLinearEqPred634 D.L D.y₀ 1 := ⟨fun x => by simp, by rw [funext core_arithmetic_mem_lem_162]; exact Set.image_id' _⟩
  refine (h 1 i a x hx j y hy).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  obtain ⟨n, c, -⟩ := (cn D).1 _ (core_arithmetic_mem_lem_812 i).1 _ (hy t ht).1 _ ((core_arithmetic_mem_lem_812 i).2.2 _ (hy t ht).1)
  have := c (IsAbsPropPred2 D 1)
  rw [show IsAbsPropPred2 D 1 * IsAbsPropPred2 D 1 = IsAbsPropPred2 D 1 from (L.matrix_eq_lem_940 1 1).symm.trans (by rw [mul_one]; rfl), core_arithmetic_mem_lem_162] at this
  beta_reduce
  rw [idealIdealDef, core_arithmetic_mem_lem_162, ← mul_left_cancel₀ n ((mul_one _).trans this), one_pow, div_one]

theorem matrix_linear_eq_lem_5054 : IsComplexAnalyticEqPred160 := by
  intro red ch artinGaloisDef_260 IsNormAbsLtPred matrix_linear_eq_lem_10440 lv core_arithmetic_le_lem_6338 val_fld_3436 complex_analytic_eq_lem_634 IsProdLePred14 cn h_step_hyp_5834 bp coreArithmeticDef_1672 D M U y M0 _ h
  classical
  obtain ⟨𝒞, c1, c2, matrix_linear_eq_lem_12938⟩ := core_arithmetic_eq_lem_7916 red artinGaloisDef_260 lv complex_analytic_eq_lem_634 IsProdLePred14 cn h_step_hyp_5834 bp D M U y M0 h
  have : ∀ a ∈ 𝒞, ∃ 𝒜 : Set (CoreArithmeticNs812 D M (D.submoduleAbsDef U y) (D.finrankDef_12 U y)), 𝒜.Finite ∧ ∀ x ∈ a.K, ∀ z w, (∀ j, 0 ≤ (z j).im) →
      D.SchemesCurvesNs116 (a.sumDef_266 z) x w → ∃ c ∈ 𝒜, c.CoreArithmeticNs1474 w := fun a ha => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, k, f, linear_recurrence_eq_lem_476, hf, lw⟩ := matrix_linear_eq_lem_12938 a ha
    refine a.matrix_linear_exists_lem_198.1.induction_on (p := fun T => ∃ 𝒜 : Set (CoreArithmeticNs812 D M (D.submoduleAbsDef U y) (D.finrankDef_12 U y)), 𝒜.Finite ∧ ∀ x ∈ T,
      ∀ (z : Fin a.m → ℂ) w, (∀ j, 0 ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x w → ∃ c ∈ 𝒜, c.CoreArithmeticNs1474 w)
      ⟨∅, Set.finite_empty, fun _ m => m.elim⟩
      (fun _ _ s ⟨𝒜, u, v⟩ => ⟨𝒜, u, fun x m => v x (s m)⟩) (fun _ _ ⟨𝒜, u, v⟩ ⟨𝒜', u', v'⟩ => ⟨_, u.union u',
        fun x m z w i t => m.elim (fun m => (v x m z w i t).imp fun _ e => ⟨.inl e.1, e.2⟩)
          fun m => (v' x m z w i t).imp fun _ e => ⟨.inr e.1, e.2⟩⟩) fun x m => ?_
    obtain ⟨n, d⟩ := (val_fld_3436 D U y h).1 x (mvpoly_poly_eq_lem_1986 m)
    obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_236 ch artinGaloisDef_260 IsNormAbsLtPred matrix_linear_eq_lem_10440 core_arithmetic_le_lem_6338 cn coreArithmeticDef_1672 M0 a n polynomial_rings_eq_lem_4406 linear_recurrence_eq_lem_476 hf lw (S := D.submoduleAbsDef U y) (Set.ext fun w => and_congr_right
      fun _ => by rw [← (matrixLinearDef_666 U).add_mem_iff_left (mvpoly_poly_eq_lem_1986 m).2, sub_add_sub_cancel]) d
    exact ⟨_, (hc.filter_mono (nhdsWithin_mono _ mvpoly_poly_eq_lem_1986)).and self_mem_nhdsWithin, {c}, Set.finite_singleton c,
      fun x m z w i t => ⟨c, rfl, m.1 m.2 z w i t⟩⟩
  choose! 𝒜 a1 a2 using this
  have := (c1.biUnion a1).fintype
  obtain ⟨k, hk⟩ : ∃ k, k = ∏ c : ↥(⋃ a ∈ 𝒞, 𝒜 a), c.1.k := ⟨_, rfl⟩
  choose d hd using fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ c) : c.1.k ∣ k)
  let e := Fintype.equivFin ↥(⋃ a ∈ 𝒞, 𝒜 a)
  let ρ := LinearMap.funLeft ℂ ℂ (Subtype.val : D.submoduleAbsDef U y → _)
  obtain ⟨π, hπ⟩ : ∃ π : CoreArithmeticNs812 D M (D.submoduleAbsDef U y) (D.finrankDef_12 U y) → _ → D.submoduleAbsDef U y, ∀ c, ∀ p ∈ c.G, (π c p).1 = c.π p :=
    ⟨fun c p => if m : p ∈ c.G then ⟨_, (c.top.2.2.2.2 p m).2⟩ else ⟨y, h.1, by simp⟩, fun c p m => by simp only [dif_pos m]⟩
  refine ⟨k, ⟨fun j => (submoduleDef_252 h_step_hyp_5834 D M (k * j)).map ρ, fun j => (submoduleDef_252 h_step_hyp_5834 D M (k * j) ⊓ core_arithmetic_eq_zero_lem_48 D (k * j)).map ρ, ↥(⋃ a ∈ 𝒞, 𝒜 a),
    inferInstance, fun c => c.1.K, fun c => c.1.O, fun c => c.1.G, fun c => π c.1, fun c p => c.1.l p ^ k, _,
    fun i => ρ ((e.symm i).1.f ^ d (e.symm i)), ⟨⟨_, mvpoly_poly_weighted_homog_eq_lem_16 h_step_hyp_5834 (submoduleDef_252 h_step_hyp_5834 D M k).zero_mem 0, rfl⟩, fun i => ⟨_, ?_, rfl⟩⟩,
    fun c => ⟨c.1.top.1, c.1.top.2.1, c.1.top.2.2.1, c.1.top.2.2.2.1, fun p m => pow_ne_zero _ (c.1.top.2.2.2.2 p m).1⟩,
    fun c j φ hφ => ?_, fun x => ?_, ?_⟩, hk ▸ Finset.prod_pos fun c _ => c.1.low.1, fun j φ =>
      ⟨exists_congr fun f => and_congr_right fun _ => eq_comm, exists_congr fun f => and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => eq_comm)⟩⟩
  · have := mvpoly_poly_weighted_homog_eq_lem_16 h_step_hyp_5834 (e.symm i).1.low.2.1 (d (e.symm i))
    rwa [← hd, ← mul_one k] at this
  · obtain ⟨f, f1, f2, rfl⟩ : ∃ f, D.ArtinGaloisNs1316 M (k * j) f ∧ (φ ∈ (submoduleDef_252 h_step_hyp_5834 D M (k * j) ⊓ core_arithmetic_eq_zero_lem_48 D (k * j)).map ρ →
        MatrixLinearNs2538 D (k * j) f) ∧ ρ f = φ := by
      by_cases c : φ ∈ (submoduleDef_252 h_step_hyp_5834 D M (k * j) ⊓ core_arithmetic_eq_zero_lem_48 D (k * j)).map ρ
      · exact c.imp fun f m => ⟨m.1.1, fun _ => matrix_linear_eq_lem_10548 cn m.1.2, m.2⟩
      · exact hφ.imp fun f m => ⟨m.1, fun n => absurd n c, m.2⟩
    obtain ⟨F, g1, g2, coreArithmeticDef_2204⟩ := c.1.ext _ f f1
    exact ⟨F, g1, fun p m => by rw [g2 p m.2, pow_mul, ← hπ _ p m.2]; rfl, fun m => coreArithmeticDef_2204 (f2 m)⟩
  · obtain ⟨γ, g, a, ha, t, t0, x', m, tr⟩ := c2 x.1 x.2
    obtain ⟨c, hc, p, hp, μ, core_arithmetic_ne_zero_lem_264, hμ⟩ := a2 a ha x' m _ _ (fun j => by simpa using t0 j) tr
    have i := core_arithmetic_mem_lem_812 (((lv D M).1 γ).1 g).1
    have n := ((cn D).1 _ i.1 _ x.2.1 _ (i.2.2 _ x.2.1)).1
    refine ⟨⟨c, Set.mem_biUnion ha hc⟩, p, hp, (μ / D.detDef_26 (IsAbsPropPred2 D γ) x.1) ^ k, pow_ne_zero _ (div_ne_zero core_arithmetic_ne_zero_lem_264 n), ?_⟩
    rintro j _ ⟨f, hf, rfl⟩
    change f x.1 = _ * f (π c p).1
    rw [hπ c p hp.2, ← pow_mul, div_pow, div_mul_eq_mul_div, ← hμ _ f hf, hf.2 γ g _ x.2.1]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ n)).symm
  · obtain ⟨ε, e1, e0⟩ := (((eventually_all.2 fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => eventually_le_nhds
      (pow_pos c.1.low.2.2.1 (d c))).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    refine ⟨ε, e0, fun c p m => (e1 c).trans ((pow_le_pow_left₀ c.1.low.2.2.1.le (c.1.low.2.2.2 p m) _).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (e c)) (norm_nonneg _))))⟩
    rw [← norm_pow, mul_pow, ← pow_mul, ← hd, norm_mul, ← hπ _ p m.2, e.symm_apply_apply]; rfl

theorem matrix_linear_eq_lem_3396 : IsComplexAnalyticEqPred216 := by
  intro core_arithmetic_le_lem_6338 h_step_hyp_5834 mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_4136 matrixLinearDef_510 D M U y M0 LinearRecurrenceNs110 h
  obtain ⟨k, A, linear_recurrence_eq_lem_476, hA⟩ := core_arithmetic_eq_lem_4136 D M U y M0 LinearRecurrenceNs110 h
  obtain ⟨C, hC⟩ := matrixLinearDef_510 _ _ A
  obtain ⟨g, O, hO, -, p⟩ := mvpolyPolyIdealDef_138 D M M0 LinearRecurrenceNs110 y h.1
  obtain ⟨E, e1, e2, -⟩ := p _ (mvpoly_poly_weighted_homog_eq_lem_16 h_step_hyp_5834 (submoduleDef_252 h_step_hyp_5834 D M 0).zero_mem 0).1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin h.1 hO)).eventually_ne one_ne_zero))
  refine ⟨C * (k₀ + 1) ^ D.finrankDef_12 U y, fun w ι _ f hf li => ?_⟩
  obtain ⟨w', e, hw⟩ : ∃ w', w + w' = k * (w + k₀) ∧ k₀ ≤ w' := by
    have := Nat.le_mul_of_pos_left (w + k₀) linear_recurrence_eq_lem_476
    exact ⟨k * (w + k₀) - w, by omega, by omega⟩
  obtain ⟨⟨mvpoly_poly_eq_lem_1986, -⟩, polynomial_rings_eq_lem_4406⟩ := hk w' hw
  have := (hC (w + k₀)).1
  have : LinearIndependent ℂ fun i => (⟨_, (hA _ _).1.2 ⟨_, e ▸ witt_subspace_eq_lem_688 h_step_hyp_5834 (hf i) mvpoly_poly_eq_lem_1986, rfl⟩⟩ : A.R (w + k₀)) :=
    Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 li c (funext fun x => by
      have := ((core_arithmetic_le_lem_6338 D U y h).2.2.2.2.2.2.2.1 (∑ i, c i • f i) _
        (sum_mem fun i _ => (submoduleDef_252 h_step_hyp_5834 D M w).smul_mem (c i) (hf i)).1.1 mvpoly_poly_eq_lem_1986.1.1 fun x hx => by
          simpa [Finset.sum_mul, mul_assoc] using congrFun (congrArg Subtype.val hc) ⟨x, hx⟩).resolve_right
        (fun z => left_ne_zero_of_mul polynomial_rings_eq_lem_4406 (z y ⟨h.1, by simp⟩)) x.1 x.2
      simpa using this)
  refine this.fintype_card_le_finrank.trans ((hC _).2.1.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end PureShimura.CombinatoricsGraphNs1064.Y
