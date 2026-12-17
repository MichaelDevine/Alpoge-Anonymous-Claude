import Proofs.Scheme.SchemeSheafIntermediateField2
import Proofs.Polynomial.PolyComplexNormLe3
import Proofs.MvPolynomial.MvpolyComplexNhdsNeZero
import Proofs.Polynomial.PolyIdealRingHomEq
import Proofs.Polynomial.PolySubmoduleLinearMapEq2
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial

open Filter Topology Polynomial

namespace aux_sym_5167.AuxNs5459.AuxNs5763

variable {k A : Type*} [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) k) A] [IsScalarTower k (MvPolynomial (Fin s) k) A]

noncomputable abbrev aux_sym_636 (y : Fin s → ℂ) : MvPolynomial (Fin s) k →+* ℂ :=
  (MvPolynomial.aeval y : MvPolynomial (Fin s) k →ₐ[k] ℂ).toRingHom

omit [Algebra k A] in
theorem continuous_of_mvpoly_lem_4 (p : MvPolynomial (Fin s) k) :
    Continuous fun y : Fin s → ℂ => aux_sym_636 y p := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def]
  simp_rw [← MvPolynomial.eval_map]
  exact MvPolynomial.continuous_eval _

omit [IsDomain A] in
theorem mvpoly_ring_hom_lem (z : A →ₐ[k] ℂ) :
    (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      aux_sym_636 (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))) := by
  refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
  · simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    simp
  · simp

theorem aux_lem_14106 {ι : Type*} [Finite ι] [IsDomain (MvPolynomial (Fin s) k)]
    [IsIntegrallyClosed (MvPolynomial (Fin s) k)] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) k) A)) (z : A →ₐ[k] ℂ) (u : A)
    (hu : ∀ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) → w u = z u → w = z)
    (h : A) (N : MvPolynomial (Fin s) k) (hN : N ≠ 0) (h_step_45501 : h ∣ algebraMap _ A N)
    (a : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε := by
  classical
  set c : Fin s → ℂ := fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i)) with hc
  have aux_sym_1439 := mvpoly_ring_hom_lem (s := s) z
  have h_step_6736 : IsIntegral (MvPolynomial (Fin s) k) u := Algebra.IsIntegral.isIntegral u
  set Q := minpoly (MvPolynomial (Fin s) k) u with hQ
  have h_step_30683 : Q.Monic := minpoly.monic h_step_6736
  have aux_sym_9943 : (Q.map (aux_sym_636 c)).eval (z u) = 0 := by
    have := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial (Fin s) k) A) (z : A →+* ℂ) u
    rw [aux_sym_1439] at this
    rw [eval_map, RingHom.coe_coe] at *
    rw [← this, ← aeval_def, minpoly.aeval, map_zero]
  have hF : Continuous fun y : Fin s → ℂ => (Q.map (aux_sym_636 y)).eval (z u) := by
    simp only [eval_map, eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ => (continuous_of_mvpoly_lem_4 _).mul continuous_const
  have hN' : N.map (algebraMap k ℂ) ≠ 0 := fun h0 =>
    hN (MvPolynomial.map_injective _ (algebraMap k ℂ).injective (by simpa using h0))
  have aux_sym_5024 : ∀ m : ℕ, ∃ y : Fin s → ℂ, ∃ r : ℂ, dist y c < 1 / (m + 1) ∧
      MvPolynomial.eval y (N.map (algebraMap k ℂ)) ≠ 0 ∧ (Q.map (aux_sym_636 y)).IsRoot r ∧
        dist r (z u) < 1 / (m + 1) := by
    intro m
    have hδ : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hU : {y | ‖(Q.map (aux_sym_636 y)).eval (z u)‖ < (1 / (m + 1) : ℝ) ^ Q.natDegree} ∩
        Metric.ball c (1 / (m + 1)) ∈ 𝓝 c := by
      refine Filter.inter_mem ?_ (Metric.ball_mem_nhds c hδ)
      refine (isOpen_lt (continuous_norm.comp hF) continuous_const).mem_nhds ?_
      simp only [Set.mem_ofPred_eq, Function.comp_apply, aux_sym_9943, norm_zero]
      positivity
    obtain ⟨y, ⟨hy1, hy2⟩, h_step_40754⟩ := mvpoly_eval_ne_zero_of_complex_lem_3 hN' hU
    obtain ⟨r, hr1, aux_sym_4352⟩ := aux_lem_23670 (h_step_30683.map (aux_sym_636 y)) (z u) hδ
      (by rwa [h_step_30683.natDegree_map])
    exact ⟨y, r, hy2, h_step_40754, hr1, by rwa [dist_eq_norm]⟩
  choose y r hyc h_step_18367 hr h_step_36076 using aux_sym_5024
  have hlift : ∀ m, ∃ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      aux_sym_636 (y m) ∧ w u = r m := by
    intro m
    obtain ⟨ψ, hψ, h_step_23711⟩ := ring_hom_alg_hom_eq_lem_13 hinj u (aux_sym_636 (y m)) (r m) (hr m)
    refine ⟨{ ψ with commutes' := fun t => ?_ }, hψ, h_step_23711⟩
    have := congrArg (fun f => f (algebraMap k (MvPolynomial (Fin s) k) t)) hψ
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) A, MvPolynomial.algebraMap_eq]
    simpa using this
  choose w hw hwu using hlift
  have hyT : Tendsto y atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (hyc m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_step_16153 : Tendsto r atTop (𝓝 (z u)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (h_step_36076 m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : ∀ x : A, ∃ L, Tendsto (fun m => w m x) U (𝓝 L) := by
    intro x
    have hx : IsIntegral (MvPolynomial (Fin s) k) x := Algebra.IsIntegral.isIntegral x
    set P := minpoly (MvPolynomial (Fin s) k) x
    have h_step_1237 : P.Monic := minpoly.monic hx
    let b : (Fin s → ℂ) → ℝ := fun y => 1 + ∑ i ∈ Finset.range P.natDegree, ‖aux_sym_636 y (P.coeff i)‖
    have hb : Continuous b :=
      continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_of_mvpoly_lem_4 _).norm)
    have hbound : ∀ m, ‖w m x‖ ≤ b (y m) := by
      intro m
      have aux_sym_5102 : (P.map (aux_sym_636 (y m))).IsRoot (w m x) := by
        have := Polynomial.hom_eval₂ P (algebraMap (MvPolynomial (Fin s) k) A) (w m : A →+* ℂ) x
        rw [hw m, RingHom.coe_coe] at this
        rw [IsRoot, eval_map, ← this, ← aeval_def, minpoly.aeval, map_zero]
      have := poly_norm_le_of_complex_lem_11 (h_step_1237.map (aux_sym_636 (y m))) aux_sym_5102
      simpa only [h_step_1237.natDegree_map, coeff_map] using this
    have aux_sym_398 : ∀ᶠ m in (U : Filter ℕ), w m x ∈ Metric.closedBall (0 : ℂ) (b c + 1) := by
      have : ∀ᶠ m in atTop, b (y m) < b c + 1 :=
        ((hb.tendsto c).comp hyT).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hU this] with m hm
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hbound m).trans hm.le
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) (b c + 1)).ultrafilter_le_nhds'
      (U.map fun m => w m x) (Ultrafilter.mem_map.2 aux_sym_398)
    exact ⟨L, hL⟩
  choose L hL using hlim
  have huniq : ∀ x v, Tendsto (fun m => w m x) U (𝓝 v) → L x = v :=
    fun x v aux_sym_6589 => tendsto_nhds_unique (hL x) aux_sym_6589
  let aux_sym_1056 : A →ₐ[k] ℂ :=
    { toFun := L
      map_one' := huniq 1 1 (by simp)
      map_mul' := fun x x' => huniq _ _ (by simpa using (hL x).mul (hL x'))
      map_zero' := huniq 0 0 (by simp)
      map_add' := fun x x' => huniq _ _ (by simpa using (hL x).add (hL x'))
      commutes' := fun t => huniq _ _ (by simp) }
  have hLc : (aux_sym_1056 : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) := by
    rw [mvpoly_ring_hom_lem z, mvpoly_ring_hom_lem aux_sym_1056]
    refine congrArg aux_sym_636 (funext fun i => huniq _ _ ?_)
    refine (((continuous_apply i).tendsto c).comp (hyT.mono_left hU)).congr fun m => ?_
    simpa using (congrArg (fun f => f (MvPolynomial.X i)) (hw m)).symm
  have h_step_8996 : aux_sym_1056 u = z u := huniq u _ ((h_step_16153.mono_left hU).congr fun m => (hwu m).symm)
  have h_step_51729 : aux_sym_1056 = z := hu aux_sym_1056 hLc h_step_8996
  have hconv : ∀ i, Tendsto (fun m => w m (a i)) U (𝓝 (z (a i))) := fun i => by
    simpa only [show L (a i) = z (a i) from congrArg (fun f : A →ₐ[k] ℂ => f (a i)) h_step_51729] using
      hL (a i)
  have aux_sym_398 : ∀ᶠ m in (U : Filter ℕ), ∀ i, ‖w m (a i) - z (a i)‖ < ε :=
    Filter.eventually_all.2 fun i => by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hconv i) ε hε
  obtain ⟨m, hm⟩ := aux_sym_398.exists
  refine ⟨w m, fun h0 => h_step_18367 m ?_, hm⟩
  obtain ⟨g, hg⟩ := h_step_45501
  have h1 := congrArg (fun f => f N) (hw m)
  simp only [RingHom.comp_apply, hg, map_mul, RingHom.coe_coe, h0, zero_mul] at h1
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  simpa using h1.symm

end aux_sym_5167.AuxNs5459.AuxNs5763

namespace aux_sym_5167.AuxNs5459

open AuxNs5763 in
theorem aux_lem_18715 : algHomComplexNormDef := by
  intro k A ι _ _ _ _ _ _ _ h a z hh ε hε
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun t => (g.commutes t).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : CharZero k := charZero_of_inj_zero fun n hn => by
    simpa using congrArg (algebraMap k ℂ) hn
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨u, hu⟩ := aux_lem_31664 k A z (aux_lem_17496 k (MvPolynomial (Fin s) k) A
    ((z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A)))
  obtain ⟨N, hN, h_step_45501⟩ :=
    alg_hom_ne_zero_lem_4 hh (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) h)
  exact aux_lem_14106 hinj z u (fun w hw hwu => by_contra fun aux_sym_8036 => hu w hw aux_sym_8036 hwu) h N hN h_step_45501 a hε

end aux_sym_5167.AuxNs5459
