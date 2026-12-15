import Proofs.MatrixLinear.NContSubmoduleExp
import Proofs.CoreArithmetic.LDerivEqCont

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace PureShimura.N.MatrixLinearNs1484
open Matrix Filter Topology PureShimura.PolynomialRingsNs280 NormedSpace PureShimura.L
open Complex hiding exp

theorem sum_eq_lem_20 {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def artinGaloisDef_34 (n : ℕ) : CoreArithmeticNs1920 n ℝ →ₗ[ℝ] CoreArithmeticNs2252 n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem artin_galois_eq_lem_4406 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] CoreArithmeticNs1920 n ℝ) :
    HasStrictFDerivAt (fun z => artinGaloisDef_34 n (exp (a z))) (artinGaloisDef_34 n ∘ₗ a).toContinuousLinearMap 0 := sum_eq_lem_20 a (artinGaloisDef_34 n)
theorem cont_matrix_eq_lem_16 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem val_lt_lem_294 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] CoreArithmeticNs1920 n ℝ)
    (b : E →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℂ) {Φ : CoreArithmeticNs2252 n → IsPolynomialRingsEqPred490 n ℂ} {g : CoreArithmeticNs2252 n} (e1 : artinGaloisDef_34 n (exp (a 0)) = g) (matrix_linear_eq_lem_6810 : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (artinGaloisDef_34 n (a p)) + b p = ξ) : Tendsto (fun p => artinGaloisDef_34 n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (artinGaloisDef_34 n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := artin_galois_eq_lem_4406 a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (artinGaloisDef_34 n (exp (a p))) + b p) _ 0 :=
    ((matrix_linear_eq_lem_6810.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X)
include hy
theorem submoduleAbsDef_2 : D.pm y * D.artinGaloisDef_152 y = -I • D.pm y := by
  have matrix_linear_eq_lem_12938 : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, matrix_linear_eq_lem_12938, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem core_arithmetic_eq_lem_192 : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, submoduleAbsDef_2 hy, smul_mul_assoc, submoduleAbsDef_2 hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem core_arithmetic_ne_zero_lem_70 {s : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} (e : matrix_linear_le_of_matrix_lem_2 D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ mvpoly_poly_eq_lem_10 s := by
  have artin_galois_le_lem_2234 : ∀ u v : IsPolynomialRingsEqPred490 D.n ℝ, mvpoly_poly_eq_lem_10 (u - v) = mvpoly_poly_eq_lem_10 u - mvpoly_poly_eq_lem_10 v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ mvpoly_poly_eq_lem_10 v) e
  have matrix_linear_eq_lem_9940 : mvpoly_poly_eq_lem_10 (fun i => (ξ i).re) = ξ - I • mvpoly_poly_eq_lem_10 fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have matrix_linear_eq_lem_662 : ∀ v, D.pm y *ᵥ mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ mvpoly_poly_eq_lem_10 v := fun v => by
    rw [matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_400, mulVec_mulVec, ← smul_mulVec, ← submoduleAbsDef_2 hy, artinGaloisDef_152]
  simp only [matrix_linear_le_of_matrix_lem_2] at e2
  rwa [matrix_linear_eq_lem_662, show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), artin_galois_le_lem_2234, artin_galois_le_lem_2234,
    mulVec_sub, mulVec_sub, matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) {x x' : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : IsPolynomialRingsEqPred490 D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (artinGaloisDef_260 D).2.2 y hy
  have core_arithmetic_le_lem_306 := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, core_arithmetic_eq_lem_192 hy, zero_mulVec, add_zero] at core_arithmetic_le_lem_306
  have t : D.SchemesCurvesNs116 (D.co y x') y x := by rw [core_arithmetic_le_lem_306]; exact (c2 x hx).2.1
  exact (a2 _ _ ((artinGaloisDef_260 D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem polynomial_rings_eq_lem_5700 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (Z : IsPolynomialRingsEqPred490 D.n ℝ) {ξ : IsPolynomialRingsEqPred490 D.n ℂ} (h : MatrixLinearNs34 D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, IsTensorLiouvilleMemPred2 D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : MatrixLinearNs34 D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [cont_matrix_eq_lem_16, ← matrix_eq_lem_400]; exact ⟨isUnit_det_of_right_inverse (core_arithmetic_eq_lem_19690 _), core_arithmetic_mem_lem_320 _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((artinGaloisDef_260 D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [matrix_linear_eq_of_matrix_lem_1158, sub_self, mulVec_zero]⟩, t2]
end

theorem core_arithmetic_eq_lem_236 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (abelian_heights_le_lem_94 : IsAbsExistsPred366) (D : PolynomialRingsNs280) (S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, matrix_linear_le_of_matrix_lem_2 D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, matrix_linear_eq_lem_6810, det_deriv_ne_zero_lem, o⟩ := abelian_heights_le_lem_94 D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℝ] CoreArithmeticNs1920 D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨matrixDef_478 D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : artinGaloisDef_34 D.n (exp (a 0)) = (1 : CoreArithmeticNs1920 D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := val_lt_lem_294 a b e1 matrix_linear_eq_lem_6810 fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show artinGaloisDef_34 D.n (ad D.L ℝ s) = ad D.L ℂ (mvpoly_poly_eq_lem_10 s) from (matrix_eq_lem_400 s).symm, det_deriv_ne_zero_lem _ rfl, ← core_arithmetic_ne_zero_lem_70 hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × IsPolynomialRingsEqPred490 D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (artinGaloisDef_34 D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact polynomial_rings_eq_lem_5700 hy ch artinGaloisDef_260 _ hp
  have z : Φ (1 : CoreArithmeticNs1920 D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, sum_eq_zero_lem_176, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx coreArithmeticDef_942
  obtain ⟨p, ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩ := hx
  exact ⟨p.1, p.1.2, core_arithmetic_le_lem_5742, inj hy ch artinGaloisDef_260 coreArithmeticDef_942 (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact core_arithmetic_le_lem_5916)⟩

theorem core_arithmetic_le_lem_5768 : IsMatrixLinearEqPred138 := by
  intro ch artinGaloisDef_260 abelian_heights_le_lem_94 _ D S h
  refine ⟨fun y hy ε => core_arithmetic_eq_lem_236 ch artinGaloisDef_260 abelian_heights_le_lem_94 D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [core_arithmetic_eq_lem_236 ch artinGaloisDef_260 abelian_heights_le_lem_94 D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ artinGaloisDef_632
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y artinGaloisDef_632 _ (neg_mem z) a
  rwa [e, mulVec_mulVec, matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec] at this

end PureShimura.N.MatrixLinearNs1484
