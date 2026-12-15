import Proofs.SchemesCurves.HyperbolicHyperbolicFinite
import Proofs.CombinatoricsGraph.PolynomialRingsNs1936CoeffNatDeg
import Proofs.PolynomialRings.PolynomialRingsNs1936MvpolyPolyExists
import Proofs.CoreArithmetic.PolynomialRingsNs1936ComplexAnalyticIff
import Proofs.MatrixLinear.PolynomialRingsNs1936AbsMem222
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial

open Filter Topology Polynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs1936

variable {k A : Type*} [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) k) A] [IsScalarTower k (MvPolynomial (Fin s) k) A]

noncomputable abbrev abelianHeightsDef_36 (y : Fin s → ℂ) : MvPolynomial (Fin s) k →+* ℂ :=
  (MvPolynomial.aeval y : MvPolynomial (Fin s) k →ₐ[k] ℂ).toRingHom

omit [Algebra k A] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1142 (p : MvPolynomial (Fin s) k) :
    Continuous fun y : Fin s → ℂ => abelianHeightsDef_36 y p := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def]
  simp_rw [← MvPolynomial.eval_map]
  exact MvPolynomial.continuous_eval _

omit [IsDomain A] in
theorem mvpoly_poly_eq_lem_454 (z : A →ₐ[k] ℂ) :
    (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      abelianHeightsDef_36 (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))) := by
  refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
  · simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    simp
  · simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 {ι : Type*} [Finite ι] [IsDomain (MvPolynomial (Fin s) k)]
    [IsIntegrallyClosed (MvPolynomial (Fin s) k)] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) k) A)) (z : A →ₐ[k] ℂ) (u : A)
    (hu : ∀ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) → w u = z u → w = z)
    (h : A) (N : MvPolynomial (Fin s) k) (hN : N ≠ 0) (h_eq_hyp_7904 : h ∣ algebraMap _ A N)
    (a : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε := by
  classical
  set c : Fin s → ℂ := fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i)) with hc
  have deriv_card_coeff_prop_lem := mvpoly_poly_eq_lem_454 (s := s) z
  have h_step_hyp_7664 : IsIntegral (MvPolynomial (Fin s) k) u := Algebra.IsIntegral.isIntegral u
  set Q := minpoly (MvPolynomial (Fin s) k) u with hQ
  have h_eq_hyp_5318 : Q.Monic := minpoly.monic h_step_hyp_7664
  have matrix_linear_eq_lem_12664 : (Q.map (abelianHeightsDef_36 c)).eval (z u) = 0 := by
    have := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial (Fin s) k) A) (z : A →+* ℂ) u
    rw [deriv_card_coeff_prop_lem] at this
    rw [eval_map, RingHom.coe_coe] at *
    rw [← this, ← aeval_def, minpoly.aeval, map_zero]
  have hF : Continuous fun y : Fin s → ℂ => (Q.map (abelianHeightsDef_36 y)).eval (z u) := by
    simp only [eval_map, eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ => (polynomial_rings_eq_of_mvpoly_poly_lem_1142 _).mul continuous_const
  have hN' : N.map (algebraMap k ℂ) ≠ 0 := fun h0 =>
    hN (MvPolynomial.map_injective _ (algebraMap k ℂ).injective (by simpa using h0))
  have core_arithmetic_exists_lem_630 : ∀ m : ℕ, ∃ y : Fin s → ℂ, ∃ r : ℂ, dist y c < 1 / (m + 1) ∧
      MvPolynomial.eval y (N.map (algebraMap k ℂ)) ≠ 0 ∧ (Q.map (abelianHeightsDef_36 y)).IsRoot r ∧
        dist r (z u) < 1 / (m + 1) := by
    intro m
    have hδ : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hU : {y | ‖(Q.map (abelianHeightsDef_36 y)).eval (z u)‖ < (1 / (m + 1) : ℝ) ^ Q.natDegree} ∩
        Metric.ball c (1 / (m + 1)) ∈ 𝓝 c := by
      refine Filter.inter_mem ?_ (Metric.ball_mem_nhds c hδ)
      refine (isOpen_lt (continuous_norm.comp hF) continuous_const).mem_nhds ?_
      simp only [Set.mem_ofPred_eq, Function.comp_apply, matrix_linear_eq_lem_12664, norm_zero]
      positivity
    obtain ⟨y, ⟨hy1, hy2⟩, h_eq_hyp_7082⟩ := mvpoly_poly_exists_lem_42 hN' hU
    obtain ⟨r, hr1, norm_le_lem_480⟩ := norm_exists_of_nat_deg_lem_4 (h_eq_hyp_5318.map (abelianHeightsDef_36 y)) (z u) hδ
      (by rwa [h_eq_hyp_5318.natDegree_map])
    exact ⟨y, r, hy2, h_eq_hyp_7082, hr1, by rwa [dist_eq_norm]⟩
  choose y r hyc h_le_hyp_5110 hr h_le_hyp_10134 using core_arithmetic_exists_lem_630
  have hlift : ∀ m, ∃ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      abelianHeightsDef_36 (y m) ∧ w u = r m := by
    intro m
    obtain ⟨ψ, hψ, h_integrable_hyp_66⟩ := core_arithmetic_eq_of_inj_lem_28 hinj u (abelianHeightsDef_36 (y m)) (r m) (hr m)
    refine ⟨{ ψ with commutes' := fun t => ?_ }, hψ, h_integrable_hyp_66⟩
    have := congrArg (fun f => f (algebraMap k (MvPolynomial (Fin s) k) t)) hψ
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) A, MvPolynomial.algebraMap_eq]
    simpa using this
  choose w hw hwu using hlift
  have hyT : Tendsto y atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (hyc m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_mem_hyp_1330 : Tendsto r atTop (𝓝 (z u)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (h_le_hyp_10134 m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : ∀ x : A, ∃ L, Tendsto (fun m => w m x) U (𝓝 L) := by
    intro x
    have hx : IsIntegral (MvPolynomial (Fin s) k) x := Algebra.IsIntegral.isIntegral x
    set P := minpoly (MvPolynomial (Fin s) k) x
    have h_step_hyp_1450 : P.Monic := minpoly.monic hx
    let b : (Fin s → ℂ) → ℝ := fun y => 1 + ∑ i ∈ Finset.range P.natDegree, ‖abelianHeightsDef_36 y (P.coeff i)‖
    have hb : Continuous b :=
      continuous_const.add (continuous_finsetSum _ fun i _ => (polynomial_rings_eq_of_mvpoly_poly_lem_1142 _).norm)
    have hbound : ∀ m, ‖w m x‖ ≤ b (y m) := by
      intro m
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : (P.map (abelianHeightsDef_36 (y m))).IsRoot (w m x) := by
        have := Polynomial.hom_eval₂ P (algebraMap (MvPolynomial (Fin s) k) A) (w m : A →+* ℂ) x
        rw [hw m, RingHom.coe_coe] at this
        rw [IsRoot, eval_map, ← this, ← aeval_def, minpoly.aeval, map_zero]
      have := coeff_nat_deg_norm_le_lem_4 (h_step_hyp_1450.map (abelianHeightsDef_36 (y m))) witt_subspace_prop_of_mvpoly_poly_lem_138
      simpa only [h_step_hyp_1450.natDegree_map, coeff_map] using this
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in (U : Filter ℕ), w m x ∈ Metric.closedBall (0 : ℂ) (b c + 1) := by
      have : ∀ᶠ m in atTop, b (y m) < b c + 1 :=
        ((hb.tendsto c).comp hyT).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hU this] with m hm
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hbound m).trans hm.le
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) (b c + 1)).ultrafilter_le_nhds'
      (U.map fun m => w m x) (Ultrafilter.mem_map.2 matrix_linear_eq_of_mvpoly_poly_lem_12)
    exact ⟨L, hL⟩
  choose L hL using hlim
  have huniq : ∀ x v, Tendsto (fun m => w m x) U (𝓝 v) → L x = v :=
    fun x v core_arithmetic_eq_lem_15176 => tendsto_nhds_unique (hL x) core_arithmetic_eq_lem_15176
  let abelianHeightsDef_72 : A →ₐ[k] ℂ :=
    { toFun := L
      map_one' := huniq 1 1 (by simp)
      map_mul' := fun x x' => huniq _ _ (by simpa using (hL x).mul (hL x'))
      map_zero' := huniq 0 0 (by simp)
      map_add' := fun x x' => huniq _ _ (by simpa using (hL x).add (hL x'))
      commutes' := fun t => huniq _ _ (by simp) }
  have hLc : (abelianHeightsDef_72 : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) := by
    rw [mvpoly_poly_eq_lem_454 z, mvpoly_poly_eq_lem_454 abelianHeightsDef_72]
    refine congrArg abelianHeightsDef_36 (funext fun i => huniq _ _ ?_)
    refine (((continuous_apply i).tendsto c).comp (hyT.mono_left hU)).congr fun m => ?_
    simpa using (congrArg (fun f => f (MvPolynomial.X i)) (hw m)).symm
  have h_step_hyp_10218 : abelianHeightsDef_72 u = z u := huniq u _ ((h_mem_hyp_1330.mono_left hU).congr fun m => (hwu m).symm)
  have h_step_hyp_58444 : abelianHeightsDef_72 = z := hu abelianHeightsDef_72 hLc h_step_hyp_10218
  have hconv : ∀ i, Tendsto (fun m => w m (a i)) U (𝓝 (z (a i))) := fun i => by
    simpa only [show L (a i) = z (a i) from congrArg (fun f : A →ₐ[k] ℂ => f (a i)) h_step_hyp_58444] using
      hL (a i)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in (U : Filter ℕ), ∀ i, ‖w m (a i) - z (a i)‖ < ε :=
    Filter.eventually_all.2 fun i => by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hconv i) ε hε
  obtain ⟨m, hm⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  refine ⟨w m, fun h0 => h_le_hyp_5110 m ?_, hm⟩
  obtain ⟨g, hg⟩ := h_eq_hyp_7904
  have h1 := congrArg (fun f => f N) (hw m)
  simp only [RingHom.comp_apply, hg, map_mul, RingHom.coe_coe, h0, zero_mul] at h1
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  simpa using h1.symm

end Arithmetic2.Hyperbolic.PolynomialRingsNs1936

namespace Arithmetic2.Hyperbolic

open PolynomialRingsNs1936 in
theorem polynomial_rings_eq_lem_4134 : NormStruct2 := by
  intro k A ι _ _ _ _ _ _ _ h a z hh ε hε
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun t => (g.commutes t).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : CharZero k := charZero_of_inj_zero fun n hn => by
    simpa using congrArg (algebraMap k ℂ) hn
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨u, hu⟩ := card_norm_ne_lem k A z (abs_mem_lem_222 k (MvPolynomial (Fin s) k) A
    ((z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A)))
  obtain ⟨N, hN, h_eq_hyp_7904⟩ :=
    matrix_linear_ne_zero_lem_106 hh (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) h)
  exact polynomial_rings_prop_of_mvpoly_poly_lem_470 hinj z u (fun w hw hwu => by_contra fun coeff_ne_zero_of_val_lem => hu w hw coeff_ne_zero_of_val_lem hwu) h N hN h_eq_hyp_7904 a hε

end Arithmetic2.Hyperbolic
