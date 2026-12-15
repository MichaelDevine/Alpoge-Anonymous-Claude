import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.CoreArithmetic.MatrixLinearNs1352CoreArithmeticMem
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs2678
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PowerSeries

namespace CoreArithmeticNs3006
variable {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A : Type} [CommRing A] {Z : IsPolynomialRingsEqPred490 n A}
theorem inj_eq_lem_154 (G : ArtinGaloisNs636 H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.matrix_linear_eq_lem_11984, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.IsCoreArithmeticEqPred2 • (ad H.L A Z * ad H.L A Z)
theorem core_arithmetic_eq_lem_8690 (G : ArtinGaloisNs636 H μ A) (t : ad H.L A Z ^ 3 = 0) (z : LinearRecurrenceNs128 H Λ Z) : IsArtinGaloisNeZeroPred6 H Λ (ex H Z) := by
  have s : IsMultiplicativeSpectrumPoint H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (inj_eq_lem_154 G t)), fun x => ?_⟩,
    ((linear_recurrence_eq_lem_772 (H := H) (S := Λ) Λ.zero_mem _).add s).add (IsMultiplicativeSpectrumPoint.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.matrix_linear_eq_lem_4996, zero_mulVec, L.sum_eq_zero_lem_176] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_lem_4996]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := matrix_eq_lem_2352 G.complex_analytic_ne_zero_lem_6.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.IsCoreArithmeticEqPred2 • (a * (b * a) - b * (a * a))
end CoreArithmeticNs3006

theorem CoreArithmeticNs3006.schemes_curves_mem_of_ideal_lem_48 {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : ArtinGaloisNs636 H μ A) (τ : A →+* B) (Z : IsPolynomialRingsEqPred490 n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.IsCoreArithmeticEqPred2, map_one]) ((mul_comm _ _).trans (G.map τ).IsCoreArithmeticEqPred2)
  rw [ex, ex, matrix_sum_eq_lem_132, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem CoreArithmeticNs3006.mvpoly_poly_tot_deg_le_lem_236 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : MatrixLinearRingNs4 B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem CoreArithmeticNs3006.ideal_exists_of_prime_lem_2 (s : PolynomialRingsNs1658) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (core_arithmetic_ne_zero_lem_70 : 3 < p) (pd : MatrixLinearNs1720 p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 s.H s.μ A) (a : CoreArithmeticNs812 s.s.N m R) (x : R →+* A)
    (Z : IsPolynomialRingsEqPred490 s.s.N A) (ok : a.ConvexMeasureSitesNs2 p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ CoreArithmeticOneNs s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, SchemesCurvesNs588 s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ CoreArithmeticNs3732 s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : MatrixLinearNs1720 p (PowerSeries A) := MatrixLinearNs1352.IsWittSubspaceLtPred2 pd
  have P := SchemesCurvesNs588.core_arithmetic_eq_of_prime_lem_26 hp (by omega) pd
  have P' := SchemesCurvesNs588.core_arithmetic_eq_of_prime_lem_26 hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := SchemesCurvesNs588.matrix_linear_eq_lem_3778 ok
  obtain ⟨ε, hε⟩ := ok.sumDef_80
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.matrix_linear_eq_zero_lem_1314, smul_pow, matrix_sum_eq_lem_132, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have core_arithmetic_le_lem_5916 := CoreArithmeticNs3006.inj_eq_lem_154 G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at core_arithmetic_le_lem_5916
  obtain ⟨Z', ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -⟩ := G'.matrix_linear_exists_of_ideal_lem_2 P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (CoreArithmeticNs3006.core_arithmetic_eq_lem_8690 (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (SchemesCurvesNs588.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.matrix_linear_eq_zero_lem_1314, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨finrankDef_12, Y, core_arithmetic_le_lem_1694, y2⟩, -⟩ := o.matrix_linear_prop_lem_1354 hp P' G' ε hε (C.comp x) Z' matrix_linear_mem_lem_1776
  have h_val_hyp_172 : CoreArithmeticNs3732 s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := linear_recurrence_eq_of_det_lem_2 matrix_linear_ne_zero_lem_38 (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse core_arithmetic_le_lem_5916).mul (isUnit_det_of_left_inverse (G'.core_arithmetic_eq_lem_22888 (Λ := ⊤)
      (LinearRecurrenceNs128.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : MatrixLinearNs1452.ArtinGaloisFramesNs _)}) matrix_linear_mem_lem_1776 _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 core_arithmetic_le_lem_5916, one_mul])
  have complexAnalyticDef_134 : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → SchemesCurvesNs588 s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      CoreArithmeticNs3732 s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := SchemesCurvesNs588.core_arithmetic_prop_of_ideal_lem_10 f (SchemesCurvesNs588.matrix_linear_le_lem f) core_arithmetic_le_lem_1694
    have d := IsCoreArithmeticEqPred1214 h_val_hyp_172 f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, CoreArithmeticNs3006.schemes_curves_mem_of_ideal_lem_48 G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : TensorLiouvilleNs16 (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.core_arithmetic_exists_lem_932 hp P m0
  obtain rfl : Y₀ = 1 := (o.core_arithmetic_dvd_lem_104 hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.core_arithmetic_eq_lem_24610 hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complexAnalyticDef_134 constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at polynomial_rings_eq_lem_4406
  have e0 : constantCoeff.comp ψ = x := (o.matrix_linear_prop_lem_1354 hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨mvpoly_poly_eq_lem_1986.1, _, mvpoly_poly_eq_lem_1986, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.sum_eq_zero_lem_176]]; exact matrix_linear_iff_of_matrix_lem_60.2 (linear_recurrence_eq_lem_772 (zero_mem _) _)⟩
  rw [e0] at mvpoly_poly_eq_lem_1986
  obtain ⟨d, hd, d0⟩ := CoreArithmeticNs3006.mvpoly_poly_tot_deg_le_lem_236 (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.log_card_sum_le_lem (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ mvpoly_poly_eq_lem_1986, ?_, ?_⟩, fun ev => ⟨_, complexAnalyticDef_134 ev ev.commutes⟩⟩
  · convert h_val_hyp_172 using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.core_arithmetic_eq_lem_15564 hp P' finrankDef_12 core_arithmetic_le_lem_1694 (d := d) d0 (SchemesCurvesNs588.ideal_lt_lem_10 d)
    rw [IsSumEqPred30, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.sum_eq_zero_lem_176, mul_zero,
      add_zero] at this
    exact this

theorem core_arithmetic_eq_lem_14464 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsIdealExistsPred62 := fun s => by
  obtain ⟨c, c0, g⟩ := IsMatrixLinearPropPred s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨core_arithmetic_ne_zero_lem_70, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact CoreArithmeticNs3006.ideal_exists_of_prime_lem_2 e.toPolynomialRingsNs1658 e.v.hp.1 core_arithmetic_ne_zero_lem_70 (coeff_nat_deg_sum_iff_lem.2 p e).2.2.1 g
end PureShimura.CoreArithmeticNs1968
