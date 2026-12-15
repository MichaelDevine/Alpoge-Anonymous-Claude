import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208
import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.MatrixLinear.LMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.ConvexMeasureSitesNs
open Matrix Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {M : ℕ} {D : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {κ I : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → IsPolynomialRingsEqPred490 D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem mvpoly_poly_iff_lem_150 {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : ConvexMeasureNs1122 (θ x) (θ y)) : linear_recurrence_le_lem θ c₀ y = linear_recurrence_le_lem θ c₀ x := funext (core_arithmetic_eq_lem_20128 h c₀)
theorem tendsto_eq_lem_170 {l : Filter I} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => arithmeticAction γ (z i)) l (𝓝[D.X] arithmeticAction γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (arithmeticAction γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => polynomial_rings_mem_lem_224 g).comp t
theorem core_arithmetic_iff_lem_334 {N : ℕ} {β : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) : γ * β⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ↔ MatrixLinearNs774 M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => core_arithmetic_exists_lem_1084 (mul_mem g (inv_mem b)) ?_⟩
  · have := matrix_dvd_lem_12 (core_arithmetic_mem_lem_1012 h) (artin_galois_eq_lem_6518 (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := matrix_dvd_lem_12 h (artin_galois_eq_lem_6518 (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem IsSubmoduleIffPred (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → matrixLinearDef_768 D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (core_arithmetic_iff_lem_334 a c.1).2 (matrix_norm_iff_of_prime_lem.2 (b.trans c.2.symm))⟩
variable (c : ComplexAnalyticNs30 D) (h : D.Base M θ 𝒯)
include c h
theorem cont_eq_lem : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c).1 (h.artin_galois_prop_lem_1672 k).1).continuousOn.comp c.matrix_linear_eq_lem_6810.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem polynomial_rings_ne_zero_of_tendsto_lem {l : Filter I} [l.NeBot] {x : I → IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ ConvexMeasureNs1122 (θ (x i)) (θ (z i))) (r : Tendsto (fun i => linear_recurrence_le_lem θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ y = u := by
  have t1 := (cont_eq_lem c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((core_arithmetic_ne_zero_lem_678 a.2 c₀).2 a.1)).symm.trans (congrArg _ (core_arithmetic_eq_lem_20128 a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem tendsto_eventually_of_prod_lem (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => linear_recurrence_le_lem θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) ∧
      Tendsto (fun i => arithmeticAction (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, polynomial_rings_iff_lem_290, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => ComplexAnalyticNs6.det_norm_le_of_mvpoly_poly_lem (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, mvpoly_poly_eq_lem_1986⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ arithmeticAction γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := polynomial_rings_iff_lem_290 _ a.1
    have p : ConvexMeasureNs1122 (linear_recurrence_le_lem θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (ComplexAnalyticNs6.norm_iff_lem_12 (core_arithmetic_prop_lem_226 h g a.1)).2
      ((ComplexAnalyticNs6.norm_iff_lem_12 p).2 (e k w).le)).trans (mvpoly_poly_eq_lem_1986 ⟨s, s1, rfl⟩)), polynomial_rings_mem_lem_224 g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (matrix_linear_eq_lem_10916 _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => arithmeticAction (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => arithmeticAction (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', polynomial_rings_ne_zero_of_tendsto_lem c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, core_arithmetic_prop_lem_226 h a.2.1 a.1.1⟩) r⟩
omit c h

theorem artin_galois_eq_lem_6632 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (ci : MatrixLinearNs2372.MatrixLinearNs1428.DerivInjStruct) : CoreArithmeticNs2176 := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v core_arithmetic_eq_lem_15176 h0
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (artin_galois_prop_lem_1672 _).1 (h.artin_galois_prop_lem_1672 k).1
  obtain ⟨f, hf⟩ := ComplexAnalyticNs6.artin_galois_eq_lem_7100 h hA core_arithmetic_eq_lem_15176 h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => linear_recurrence_le_lem θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v core_arithmetic_eq_lem_15176).div (hA _ v core_arithmetic_eq_lem_15176) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, matrix_linear_eq_lem_4104⟩ := c.bij.1 v core_arithmetic_eq_lem_15176
  obtain ⟨T, hT, t0⟩ := h.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ m
  obtain ⟨g, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := tendsto_eventually_of_prod_lem c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (h.sep _ core_arithmetic_le_lem_1694 _ m).1 (matrix_linear_prop_lem_1048 IsWittSubspaceLtPred50 h0 fun b => (congrFun h_eventually_hyp_96 b).symm)
  have t := tendsto_eq_lem_170 mvpoly_poly_eq_lem_1986 h_val_hyp_172
  rw [← polynomial_rings_eq_lem_4406] at t
  have t' := (c.matrix_linear_eq_lem_6810.2 _ m).tendsto.comp t
  rw [matrix_linear_eq_lem_4104] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → linear_recurrence_le_lem θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := polynomial_rings_mem_lem_224 b a.1
  have k := (mvpoly_poly_iff_lem_150 (core_arithmetic_prop_lem_226 h mvpoly_poly_eq_lem_1986 w)).trans ((mvpoly_poly_iff_lem_150 (core_arithmetic_prop_lem_226 h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (polynomial_rings_mem_lem_224 mvpoly_poly_eq_lem_1986 w)).2.1
  change ψ (linear_recurrence_le_lem θ c₀ (c.pt (c.cd (arithmeticAction β (arithmeticAction (g u) (z u))))) ∘ f) = c.cd (arithmeticAction β (arithmeticAction (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => linear_recurrence_le_lem θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end PureShimura.Z.ConvexMeasureSitesNs
