import Proofs.CoreArithmetic.LinearRecurrenceNs94NormLeMatrix
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.CoreArithmetic.ConvexMeasureNs1604CoreArithmeticEq
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs.MatrixLinearNs1352
open Matrix Filter Topology PureShimura.L PureShimura.ArtinGaloisNs1350
open NormedSpace (exp)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸))
include cl
theorem sumDef_12 {c : ℝ → 𝔸} {X : 𝔸} (d : HasDerivAt c X 0) (e : c 0 = exp 0) (m : ∀ᶠ t in 𝓝 0, c t ∈ C) : exp X ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  have t := (tendsto_nat_floor_div_atTop.comp tendsto_inv_nhdsGT_zero).smul k
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [(m.and ((e ▸ d.continuousAt.tendsto).eventually h.eventually_right_inverse)).filter_mono nhdsWithin_le_nhds,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, a.2]
  exact pow_mem a.1 _
theorem core_arithmetic_mem_lem_180 {A : 𝔸} (m : ∀ᶠ t : ℝ in 𝓝 0, Ring.inverse (1 - t • A) * (1 + t • A) ∈ C) : exp (A + A) ∈ C := by
  have a := (hasDerivAt_id (0 : ℝ)).smul_const A
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)).comp_hasDerivAt_of_eq 0 (a.const_sub 1) (by simp)
  exact sumDef_12 cl (by simpa using b.fun_mul (a.const_add 1)) (by simp) m
end

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] {A : CoreArithmeticNs1920 n R}
def ideal_norm_ideal_iff_lem (A : CoreArithmeticNs1920 n R) : CoreArithmeticNs1920 n R := (1 - A)⁻¹ * (1 + A)
variable (L R) in
def CoreArithmeticNs1054 : Prop := ∀ x u v, ad L R x *ᵥ ad L R (ad L R x *ᵥ u) *ᵥ ad L R x *ᵥ v = 0
theorem val_eq_lem_8 (τ : R →+* S) (v : IsPolynomialRingsEqPred490 n R) : ad L S (τ ∘ v) = (ad L R v).map τ := by ext; simp [ad, Matrix.sum_apply]
theorem CoreArithmeticNs1054.deriv_norm_integral_le_lem_2 (h : CoreArithmeticNs1054 L S) (τ : R →+* S) (i : Function.Injective τ) : CoreArithmeticNs1054 L R := fun x u v => funext fun k => i (by
  have m : ∀ a b : IsPolynomialRingsEqPred490 n R, ad L S (τ ∘ a) *ᵥ (τ ∘ b) = τ ∘ (ad L R a *ᵥ b) := fun a b => funext fun k => by
    rw [val_eq_lem_8]; exact (τ.map_mulVec _ _ k).symm
  have := congrFun (h (τ ∘ x) (τ ∘ u) (τ ∘ v)) k
  simp only [m] at this
  exact this.trans (map_zero τ).symm)
theorem det_eq_lem_140 (u : IsUnit (1 - A).det) : (1 - A) * ideal_norm_ideal_iff_lem A = 1 + A := mul_nonsing_inv_cancel_left _ _ u
theorem det_eq_lem_172 (u : IsUnit (1 - A).det) {B C : CoreArithmeticNs1920 n R} (h : (1 - A) * B = (1 - A) * C) : B = C :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel h
theorem matrix_linear_mem_lem_2154 (u : IsUnit (1 - A).det) (u' : IsUnit (1 - -A).det) : ideal_norm_ideal_iff_lem A * ideal_norm_ideal_iff_lem (-A) = 1 := det_eq_lem_172 u (by
  rw [← mul_assoc, det_eq_lem_140 u, ← sub_neg_eq_add, det_eq_lem_140 u', mul_one, sub_eq_add_neg])
theorem matrix_linear_eq_lem_7736 (u : IsUnit (1 - A).det) {B : CoreArithmeticNs1920 n R} (h : B * A = A * B) : ideal_norm_ideal_iff_lem A * B = B * ideal_norm_ideal_iff_lem A := det_eq_lem_172 u (by
  rw [← mul_assoc, det_eq_lem_140 u, ← mul_assoc, show (1 - A) * B = B * (1 - A) by rw [sub_mul, mul_sub, h, one_mul, mul_one],
    mul_assoc, det_eq_lem_140 u, add_mul, mul_add, h, one_mul, mul_one])
theorem det_eq_lem_108 (τ : R →+* S) : (1 - A.map τ).det = τ (1 - A).det := by rw [τ.map_det, map_sub, map_one]; rfl
theorem det_eq_lem_386 (u : IsUnit (1 - A).det) (τ : R →+* S) : (ideal_norm_ideal_iff_lem A).map τ = ideal_norm_ideal_iff_lem (A.map τ) := by
  have u' : IsUnit (1 - A.map τ).det := det_eq_lem_108 τ ▸ u.map τ
  have := congrArg τ.mapMatrix (det_eq_lem_140 u)
  rw [map_mul, map_sub, map_add, map_one] at this
  exact det_eq_lem_172 u' (this.trans (det_eq_lem_140 u').symm)
theorem matrix_linear_eq_lem_3184 (h : CoreArithmeticNs1054 L R) {x : IsPolynomialRingsEqPred490 n R} (u : IsUnit (1 - ad L R x).det) : PureShimura.L.MatrixLinearNs2814 L (ideal_norm_ideal_iff_lem (ad L R x)) := fun a => by
  have s : ∀ a, ∃ b, a = (1 - ad L R x) *ᵥ b := fun a => ⟨(1 - ad L R x)⁻¹ *ᵥ a, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  have r : ideal_norm_ideal_iff_lem (ad L R x) * (1 - ad L R x) = 1 + ad L R x := (matrix_linear_eq_lem_7736 u (by noncomm_ring)).trans (det_eq_lem_140 u)
  refine det_eq_lem_172 u (ext_iff_mulVec.2 fun b => ?_)
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨b, rfl⟩ := s b
  rw [← mul_assoc, det_eq_lem_140 u, mulVec_mulVec a, r, ← mul_assoc, mulVec_mulVec b (_ * _ * _), mul_assoc (_ * _), r]
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7996, mulVec_add, mulVec_sub, h x a b]
  rw [matrix_linear_eq_lem_128 x a b]
  abel
end

theorem cont_matrix_det_mem_lem {n : ℕ} {A : CoreArithmeticNs1920 n ℝ} (u : IsUnit (1 - A).det) : ContinuousAt ideal_norm_ideal_iff_lem A :=
  ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt u.unit)).comp (f := fun A => 1 - A) (by fun_prop)).mul (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem core_arithmetic_mem_of_closed_lem_2 {n : ℕ} {C : Submonoid (CoreArithmeticNs1920 n ℝ)} (cl : IsClosed (C : Set (CoreArithmeticNs1920 n ℝ))) {A : CoreArithmeticNs1920 n ℝ}
    (m : ∀ᶠ t : ℝ in 𝓝 0, ideal_norm_ideal_iff_lem (t • A) ∈ C) : exp (A + A) ∈ C := core_arithmetic_mem_lem_180 cl (by simpa only [ideal_norm_ideal_iff_lem, nonsing_inv_eq_ringInverse] using m)

theorem artin_galois_exists_lem_8 (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) {D : PolynomialRingsNs280} (h : CoreArithmeticNs1054 D.L ℂ) (S : Submonoid (CoreArithmeticNs1920 D.n ℝ)) (hS : ∀ x d, IsUnit (1 - ad D.L ℚ x).det →
    CoreArithmeticNs3762.ArtinGaloisNs3002 D D d (ideal_norm_ideal_iff_lem (ad D.L ℚ x)) → (ideal_norm_ideal_iff_lem (ad D.L ℚ x)).map (Rat.castHom ℝ) ∈ S) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    exp (ad D.L ℝ v) ∈ closure (S : Set (CoreArithmeticNs1920 D.n ℝ)) := by
  have hr := h.deriv_norm_integral_le_lem_2 Complex.ofRealHom Complex.ofReal_injective
  have hq := hr.deriv_norm_integral_le_lem_2 (Rat.castHom ℝ) Rat.cast_injective
  have c : Continuous (ad D.L ℝ) := (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
  have matrix_linear_eq_lem_8260 : ∀ {p : IsPolynomialRingsEqPred490 D.n ℝ → Prop}, (∀ᶠ x in 𝓝 0, p x) → ∀ᶠ x in 𝓝 0, p x ∧ p (-x) := fun e =>
    e.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually e)
  have e1 : ∀ᶠ x in 𝓝 0, IsUnit (1 - ad D.L ℝ x).det :=
    (((continuous_const.sub c).matrix_det.continuousAt (x := 0)).eventually_ne (by simp [sum_eq_zero_lem_176])).mono fun _ => Ne.isUnit
  have e2 : ∀ᶠ x in 𝓝 0, CoreArithmeticNs1730 D (ideal_norm_ideal_iff_lem (ad D.L ℝ x)) := by
    have t : Tendsto (fun x => ideal_norm_ideal_iff_lem (ad D.L ℝ x)) (𝓝 0) (𝓝[{g | N.MatrixLinearNs34 D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [sum_eq_zero_lem_176, ideal_norm_ideal_iff_lem, Function.comp_def] using ((cont_matrix_det_mem_lem e1.self_of_nhds).comp c.continuousAt).tendsto, (matrix_linear_eq_lem_8260 e1).mono fun x a =>
        ⟨isUnit_det_of_right_inverse (matrix_linear_mem_lem_2154 a.1 (matrix_linear_eq_lem_11984 (L := D.L) x ▸ a.2)), matrix_linear_eq_lem_3184 hr a.1⟩⟩
    exact (t.eventually ((gp D).2.2.2.1 _ univ_mem)).mono fun x ⟨w, _, e⟩ => e ▸ ((gp D).2.2.1 _ ((gp D).2.1 w)).1
  have matrix_linear_eq_lem_9940 : ∀ᶠ x in 𝓝 0, ideal_norm_ideal_iff_lem (ad D.L ℝ x) ∈ S.topologicalClosure := by
    refine (matrix_linear_eq_lem_8260 (e1.and e2)).eventually_nhds.mono fun x a => mem_closure_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.1 (DenseRange.piMap (fun _ => Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually a).mono ?_)
      ((cont_matrix_det_mem_lem a.self_of_nhds.1.1).comp c.continuousAt).tendsto
    rintro _ ⟨⟨q, rfl⟩, b⟩
    have k : ∀ q : IsPolynomialRingsEqPred490 D.n ℚ, IsUnit (1 - ad D.L ℝ (Rat.castHom ℝ ∘ q)).det ∧ CoreArithmeticNs1730 D (ideal_norm_ideal_iff_lem (ad D.L ℝ (Rat.castHom ℝ ∘ q))) →
        IsUnit (1 - ad D.L ℚ q).det ∧ D.Hom D (ideal_norm_ideal_iff_lem (ad D.L ℚ q)) := fun q b => by
      rw [val_eq_lem_8, det_eq_lem_108, isUnit_map_iff] at b
      exact ⟨b.1, matrix_linear_eq_lem_3184 hq b.1, (det_eq_lem_386 b.1 (Rat.castHom ℝ) ▸ b.2.2 :)⟩
    obtain ⟨u, a1⟩ := k q b.1
    obtain ⟨u', a2⟩ := k (-q) (by rw [show Rat.castHom ℝ ∘ (-q) = -(Rat.castHom ℝ ∘ q) from funext fun _ => map_neg _ _]; exact b.2)
    rw [matrix_linear_eq_lem_11984] at u' a2
    obtain ⟨d, hd⟩ := PureShimura.ConvexMeasureNs1604.core_arithmetic_exists_lem_268 a1 a2 (mul_eq_one_comm.1 (matrix_linear_mem_lem_2154 u u')) (matrix_linear_mem_lem_2154 u u')
    have := hS q d u hd
    rwa [det_eq_lem_386 u, ← val_eq_lem_8] at this
  have := core_arithmetic_mem_of_closed_lem_2 S.isClosed_topologicalClosure (A := ad D.L ℝ ((2 : ℝ)⁻¹ • v)) (by
    simp only [← matrix_linear_eq_zero_lem_1314]
    exact ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ ((2 : ℝ)⁻¹ • v))).eventually matrix_linear_eq_lem_9940)
  rwa [← matrix_linear_eq_lem_7480, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero] at this

theorem polynomial_rings_prop_of_submodule_sum_lem (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (ch : N.PolynomialRingsMapsNs) (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) (matrix_linear_iff_lem_120 : MatrixLinearNs832.matrixMatrixDef_282) : IsArtinGaloisExistsPred582 :=
    fun D 𝔱 ρ C M T o m one M0 LinearRecurrenceNs110 is => by
  have sumDef_200 : D.y₀ ∈ D.X := one.1.1.1
  obtain ⟨x, hx, rat⟩ : ∃ x, o.pr x = D.y₀ ∧ m.WittSubspaceNs42 AlgebraicNumbers x := by
    obtain ⟨a, e, h, -⟩ := is.prodDef_104
    obtain ⟨s, hs⟩ := h (o.sec D.y₀)
    rw [(o.sc _ sumDef_200).1, show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (D := D) (D' := D) 1 D.y₀ = D.y₀ by simp [CoreArithmeticNs3762.mvpoly_poly_eq_lem_4]] at hs
    by_cases z : ∀ i, T.ev (o.sec D.y₀) (m.z i) = 0
    · exact ⟨_, (o.sc _ sumDef_200).1, fun i => z i ▸ zero_mem _⟩
    obtain ⟨i₀, z⟩ := not_forall.1 z
    refine ⟨(Units.mk0 _ z)⁻¹ • o.sec D.y₀, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc _ sumDef_200).1, fun i => ?_⟩
    rw [show T.ev _ (m.z i) = _ * T.ev _ (m.z i) from m.matrix_linear_mem_lem_1776 i _ _, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div, hs i, hs i₀,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hs i₀ ▸ z)), ← Finset.prod_div_distrib]
    exact prod_mem fun j _ => MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C M0 LinearRecurrenceNs110 (matrix_linear_iff_lem_120 D _ 𝔱 one.1).1 _ _
  refine ⟨x, hx, rat, fun d f hf h => ?_⟩
  have polynomialRingsDef_452 : ∀ x, o.pr x ∈ D.X := fun x => o.im.1.le ⟨x, rfl⟩
  have matrix_linear_mem_lem_1776 : ∀ x, T.ev x f = 0 ↔ T.ev (o.sec (o.pr x)) f = 0 := fun x => by
    obtain ⟨s, e⟩ := (o.im.2 _ x).1 (o.sc _ (polynomialRingsDef_452 x)).1
    nth_rewrite 1 [e]
    rw [show T.ev (s • _) f = _ * T.ev _ f from hf s _, mul_eq_zero_iff_left (pow_ne_zero d s.ne_zero)]
  have cont : ContinuousOn (fun y => T.ev (o.sec y) f) D.X := by
    obtain ⟨A, a, b⟩ := T.val_lt_lem_294 f
    obtain ⟨N, p, q⟩ := (o.op A).1 a
    obtain ⟨φ, c, e⟩ := ((o.polynomial_rings_iff_lem_218 N d (fun y => T.ev (o.sec y) f) p).2 ⟨1, fun _ => 1, fun _ => f, fun _ => ⟨hf, fun g γ r e => b g (q g γ r e)⟩,
      fun y _ => by simp⟩).1.1
    exact (c.continuousOn.comp ((ch D).1 _ sumDef_200).1 (Set.mapsTo_image _ _)).congr e
  let S := ((Submonoid.centralizer {CoreArithmeticNs3762.matrixMatrixDef_106 ρ.ω}).comap o.mat).map ((Rat.castHom ℝ).mapMatrix.toMonoidHom.comp o.mat)
  by_contra linear_recurrence_eq_lem_96
  refine (T.ind {f} ((linearIndepOn_singleton_iff AlgebraicNumbers).2 linear_recurrence_eq_lem_96)).ne_zero rfl (funext fun x' => (matrix_linear_mem_lem_1776 x').2 ?_)
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ sumDef_200).2.2.1 _ (polynomialRingsDef_452 x')
  have a := artin_galois_exists_lem_8 gp (LinearRecurrenceNs94.log_norm_eventually_lem_2 ρ.wt) S (fun q d u k => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨d, k⟩
    refine ⟨g, ?_, congrArg (·.map (Rat.castHom ℝ)) hg⟩
    rintro _ rfl
    rw [hg]
    refine (matrix_linear_eq_lem_7736 u ?_).symm
    simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.cen.2.1 (Pi.single i 1))
    rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by
      simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl] at this
    exact this) v
  have b : o.pr x' ∈ closure {y ∈ D.X | T.ev (o.sec y) f = 0} := e ▸ map_mem_closure (f := (· *ᵥ D.y₀))
    (continuous_id.matrix_mulVec continuous_const) a (by
      rintro _ ⟨g, k, rfl⟩
      have e : o.pr (g • x) = _ := hx ▸ o.eqv g x
      exact (e ▸ ⟨polynomialRingsDef_452 _, (matrix_linear_mem_lem_1776 _).1 (h g (k _ rfl).symm)⟩ : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (o.mat g) D.y₀ ∈ {y ∈ D.X | T.ev (o.sec y) f = 0}))
  exact ((cont _ (polynomialRingsDef_452 x')).mono fun _ h => h.1).eq_const_of_mem_closure b fun _ h => h.2

end PureShimura.SchemesCurvesNs.MatrixLinearNs1352
