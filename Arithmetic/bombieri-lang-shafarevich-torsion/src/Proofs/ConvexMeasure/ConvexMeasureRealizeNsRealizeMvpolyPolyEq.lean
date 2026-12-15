module
public import Proofs.AbelianHeights.MatrixAbsMatrix
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ConvexMeasureRealizeNs

open MeasureTheory MvPolynomial MatrixLinearAnalyticNs

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
  {ε : CoreArithmeticNs3768 g M → ℂ}

private theorem mvpoly_poly_eq_lem_682 (P : MvPolynomial (CoreArithmeticNs3768 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * matrixDef_362 M τ z (σ c)) P z = mvpolyPolyDef_88 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * matrixDef_362 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1114 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L)
    (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε (P * Q) z =
      mvpolyPolyDef_88 s τ σ ε P z * mvpolyPolyDef_88 s τ σ ε Q z := by
  simp [mvpolyPolyDef_88, MvPolynomial.eval₂_mul]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1056 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L)
    (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε (P + Q) z =
      mvpolyPolyDef_88 s τ σ ε P z + mvpolyPolyDef_88 s τ σ ε Q z := by
  simp [mvpolyPolyDef_88, MvPolynomial.eval₂_add]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_62
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z = 0 := by
  have hP : P ∈ mvpolyPolyIdealDef_146 L s τ M σ ε := by
    rw [← det_exists_lem_30]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← mvpoly_poly_eq_lem_682]
  exact h1

private theorem diff_prop_of_mvpoly_poly_lem_2 (hτ : Siegel τ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    Differentiable ℂ (mvpolyPolyDef_88 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyPolyDef_88 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvpolyPolyDef_88]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvpolyPolyDef_88 s τ σ ε (p + q) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z + mvpolyPolyDef_88 s τ σ ε q z :=
      funext fun z => polynomial_rings_eq_of_mvpoly_poly_lem_1056 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvpolyPolyDef_88 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z * (ε c * matrixDef_362 M τ z (σ c)) := by
      funext z
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114]
      simp [mvpolyPolyDef_88]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (diff_eq_lem_16 hτ.2 (σ c)))

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1020
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z = mvpolyPolyDef_88 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_62 det_exists_lem_30 h0 z
  simp only [mvpolyPolyDef_88, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem complex_analytic_ne_zero_of_mvpoly_poly_lem_4 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvpolyPolyDef_88 s τ σ ε P z ≠ 0 := by
  refine convex_measure_ne_zero_of_diff_lem_2 (diff_prop_of_mvpoly_poly_lem_2 hτ P) ?_
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  apply h
  have hP : P ∈ mvpolyPolyIdealDef_146 L s τ M σ ε := by
    rw [mvpolyPolyIdealDef_146, RingHom.mem_ker]
    funext z
    rw [mvpoly_poly_eq_lem_682]
    exact core_arithmetic_eq_lem_7230 z
  rw [← det_exists_lem_30] at hP
  exact hP

private theorem mvpoly_poly_ne_zero_lem_264 (hM : 0 < M) (k : mvpolyPolyDef_804 hM ρ) :
    ∃ P Q : MvPolynomial (CoreArithmeticNs3768 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem mvpoly_poly_ne_zero_lem_62 (hM : 0 < M) (k : mvpolyPolyDef_804 hM ρ) :
    ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := mvpoly_poly_ne_zero_lem_264 hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem diff_eq_of_mvpoly_poly_lem_6 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, mvpolyPolyDef_1036 s τ σ ε ρ k z =
        mvpolyPolyDef_88 s τ σ ε P z / mvpolyPolyDef_88 s τ σ ε Q z ∧
      DifferentiableAt ℂ (mvpolyPolyDef_1036 s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨h_mvpoly_poly_hyp_10, h_ne_zero_hyp_604, core_arithmetic_exists_lem_758, h_eq_hyp_9734⟩ : ∃ h_mvpoly_poly_hyp_10 : MvPolynomial (CoreArithmeticNs3768 g M) L ×
      MvPolynomial (CoreArithmeticNs3768 g M) L, ρ h_mvpoly_poly_hyp_10.2 ≠ 0 ∧ k = ρ h_mvpoly_poly_hyp_10.1 / ρ h_mvpoly_poly_hyp_10.2 ∧
      mvpolyPolyDef_1036 s τ σ ε ρ k = fun z =>
        mvpolyPolyDef_88 s τ σ ε h_mvpoly_poly_hyp_10.1 z / mvpolyPolyDef_88 s τ σ ε h_mvpoly_poly_hyp_10.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [mvpolyPolyDef_1036, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have h_step_hyp_10702 : ρ (h_mvpoly_poly_hyp_10.1 * Q) = ρ (P * h_mvpoly_poly_hyp_10.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h_ne_zero_hyp_604 hQ).1 (core_arithmetic_exists_lem_758.symm.trans hk)
  have hP0 := diff_prop_of_mvpoly_poly_lem_2 (s := s) (σ := σ) (ε := ε) hτ h_mvpoly_poly_hyp_10.1
  have h_eq_hyp_802 := diff_prop_of_mvpoly_poly_lem_2 (s := s) (σ := σ) (ε := ε) hτ h_mvpoly_poly_hyp_10.2
  filter_upwards [complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 h_ne_zero_hyp_604,
    complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hQ] with z h_step_hyp_21172 hz
  rw [h_eq_hyp_9734]
  refine ⟨?_, ?_⟩
  · have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_1020 det_exists_lem_30 h_step_hyp_10702 z
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114] at h1
    rw [div_eq_div_iff h_step_hyp_21172 hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((h_eq_hyp_802 z).fun_inv h_step_hyp_21172)

private theorem convex_measure_prop_lem_304 [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem convex_measure_eq_lem_6822 [NumberField L] (hM : 0 < M) (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (R : Subalgebra L (mvpolyPolyDef_804 hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, mvpolyPolyDef_1036 s τ σ ε ρ (((a * b : R) : mvpolyPolyDef_804 hM ρ) : F) z =
        mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F) z *
          mvpolyPolyDef_1036 s τ σ ε ρ ((b : mvpolyPolyDef_804 hM ρ) : F) z) ∧
      (∀ a b : R, mvpolyPolyDef_1036 s τ σ ε ρ (((a + b : R) : mvpolyPolyDef_804 hM ρ) : F) z =
        mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F) z +
          mvpolyPolyDef_1036 s τ σ ε ρ ((b : mvpolyPolyDef_804 hM ρ) : F) z) ∧
      (∀ a : L, mvpolyPolyDef_1036 s τ σ ε ρ
        (((algebraMap L R a : R) : mvpolyPolyDef_804 hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := convex_measure_prop_lem_304 R hR
  choose PQ h_step_hyp_32500 hPQ using fun a : R => mvpoly_poly_ne_zero_lem_62 hM (a : mvpolyPolyDef_804 hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F) z =
        mvpolyPolyDef_88 s τ σ ε (PQ a).1 z / mvpolyPolyDef_88 s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F)) z) ∧
      mvpolyPolyDef_88 s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → mvpolyPolyDef_88 s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 (h_step_hyp_32500 a) (hPQ a),
        complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 (h_step_hyp_32500 a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 (h_step_hyp_32500 a) (hPQ a),
        complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 (h_step_hyp_32500 a),
        complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hP] with z hz hz' h_step_hyp_31188
      exact ⟨hz, hz', fun _ => h_step_hyp_31188⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      mvpolyPolyDef_1036 s τ σ ε ρ (((a * b : R) : mvpolyPolyDef_804 hM ρ) : F) z =
        mvpolyPolyDef_88 s τ σ ε ((PQ a).1 * (PQ b).1) z /
          mvpolyPolyDef_88 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (h_step_hyp_32500 a) (h_step_hyp_32500 b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      mvpolyPolyDef_1036 s τ σ ε ρ (((a + b : R) : mvpolyPolyDef_804 hM ρ) : F) z =
        mvpolyPolyDef_88 s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          mvpolyPolyDef_88 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (h_step_hyp_32500 a) (h_step_hyp_32500 b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (h_step_hyp_32500 a) (h_step_hyp_32500 b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, mvpolyPolyDef_1036 s τ σ ε ρ
      (((algebraMap L R a : R) : mvpolyPolyDef_804 hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30
      (k := (((algebraMap L R a : R) : mvpolyPolyDef_804 hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [mvpolyPolyDef_88]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, polynomial_rings_eq_of_mvpoly_poly_lem_1056, polynomial_rings_eq_of_mvpoly_poly_lem_1114,
      polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : mvpolyPolyDef_804 hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem convex_measure_eq_lem_7520 (hM : 0 < M) (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) (a b : mvpolyPolyDef_804 hM ρ) :
    ∀ᵐ z, mvpolyPolyDef_1036 s τ σ ε ρ ((a / b : mvpolyPolyDef_804 hM ρ) : F) z =
      mvpolyPolyDef_1036 s τ σ ε ρ (a : F) z / mvpolyPolyDef_1036 s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨ArtinGaloisNs1868, h_step_hyp_34288⟩, hQa, ha⟩ := mvpoly_poly_ne_zero_lem_62 hM a
  obtain ⟨⟨PolynomialRingsNs1260, AlgebraicNumbers⟩, hQb, hb⟩ := mvpoly_poly_ne_zero_lem_62 hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ PolynomialRingsNs1260 = 0
  · have polynomial_rings_eq_lem_496 : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : mvpolyPolyDef_804      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  polynomial_rings_eq_lem_496, div_zero, map_zero, zero_div]
    filter_upwards [diff_eq_of_mvpoly_poly_lem_6           hτ det_exists_lem_30 (by simp) hab,
      diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, polynomial_rings_eq_zero_of_mvpoly_poly_lem_62          det_exists_lem_30 hPb z]
    simp [mvpolyPolyDef_88]
  · have hab : ((a / b : mvpolyPolyDef_804 hM ρ) : F) = ρ (ArtinGaloisNs1868 * AlgebraicNumbers) / ρ (h_step_hyp_34288 * PolynomialRingsNs1260) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 hQa ha, diff_eq_of_mvpoly_poly_lem_6 hτ det_exists_lem_30 hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114, div_div_div_eq]

end Realize

theorem norm_integral_le_of_mvpoly_poly_lem {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
    {ε : CoreArithmeticNs3768 g M → ℂ} (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (hsep : IsMvpolyPolyPropPred128 hM ρ s τ σ ε) :
    ∫⁻ z in IsMatrixAbsMatrixExistsPred2 τ M, (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.IsCoeffNormSumEqPred s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : CoreArithmeticNs3768 g M =>
    IsFractionRing.div_surjective (A := m.ring) (IsDiffMatrixMatrixEventuallyPred hM ρ c')
  have log_height_le_lem_26 : ∀ c', ∀ᵐ z, mvpolyPolyDef_1036 s τ σ ε ρ (ρ (X c') / ρ (X (IsMatrixLinearLtPred38 hM))) z =
      mvpolyPolyDef_1036 s τ σ ε ρ ((p c' : mvpolyPolyDef_804 hM ρ) : F) z /
        mvpolyPolyDef_1036 s τ σ ε ρ ((q c' : mvpolyPolyDef_804 hM ρ) : F) z := by
    intro c'
    filter_upwards [convex_measure_eq_lem_7520 hM hτ det_exists_lem_30 (p c' : mvpolyPolyDef_804 hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (IsMatrixLinearLtPred38 hM)) =
        (((p c' : mvpolyPolyDef_804 hM ρ) / (q c' : mvpolyPolyDef_804 hM ρ) :
          mvpolyPolyDef_804 hM ρ) : F) := by
      rw [← (show ((IsDiffMatrixMatrixEventuallyPred hM ρ c' : mvpolyPolyDef_804 hM ρ) : F) =
        ρ (X c') / ρ (X (IsMatrixLinearLtPred38 hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have core_arithmetic_eq_lem_7230 := (convex_measure_eq_lem_6822 hM hτ det_exists_lem_30 m.ring m.ring_fg).and (ae_all_iff.2 log_height_le_lem_26)
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_25710⟩ := core_arithmetic_eq_lem_7230.exists_mem
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_37140⟩ := hsep
  have val_fld_2864 : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 core_arithmetic_eq_lem_15176, IsConvexMeasureExistsPred82⟩
  set PolynomialRingsNs498 := IsMatrixAbsMatrixExistsPred2 τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with h_ne_zero_hyp_1368
  have h_measurable_hyp_22 : MeasurableSet PolynomialRingsNs498 := (measurable_prop_of_matrix_lem hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    mvpolyPolyDef_1036 s τ σ ε ρ ((m.coord j : mvpolyPolyDef_804 hM ρ) : F) z
  let h_det_hyp_84 : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have h_measurable_hyp_82 : Measurable h_det_hyp_84 := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have diff_det_eq_of_matrix_lem_6 : h_det_hyp_84 = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [h_det_hyp_84, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [diff_det_eq_of_matrix_lem_6]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := PolynomialRingsNs498 ∩ h_det_hyp_84 ⁻¹' {0}ᶜ with hA
  have h_measurable_hyp_14 : MeasurableSet A := h_measurable_hyp_22.inter (h_measurable_hyp_82 (measurableSet_singleton 0).compl)
  have h_mem_hyp_2796 : ∀ z ∈ PolynomialRingsNs498, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have h_step_hyp_15192 : ∀ z ∈ A, z ∈ v := fun z hz => h_mem_hyp_2796 z hz.1
  have h_mem_hyp_2498 : ∀ z ∈ A, z ∈ IsMatrixAbsMatrixExistsPred2 τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => mvpolyPolyDef_1036 s τ σ ε ρ ((a : mvpolyPolyDef_804 hM ρ) : F) z
      map_one' := by simpa using (h_step_hyp_25710 z (h_step_hyp_15192 z hz)).1.2.2.1 1
      map_mul' := (h_step_hyp_25710 z (h_step_hyp_15192 z hz)).1.1
      map_zero' := by simpa using (h_step_hyp_25710 z (h_step_hyp_15192 z hz)).1.2.2.1 0
      map_add' := (h_step_hyp_25710 z (h_step_hyp_15192 z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (h_step_hyp_25710 _ (h_step_hyp_15192 _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨c', hc'⟩ := h_step_hyp_37140 z.1 (h_mem_hyp_2498 _ z.2.1) z'.1 (h_mem_hyp_2498 _ z'.2.1)
      (fun e => coeff_ne_zero_of_val_lem (Subtype.ext e))
    apply hc'
    rw [(h_step_hyp_25710 _ (h_step_hyp_15192 _ z.2.1)).2 c', (h_step_hyp_25710 _ (h_step_hyp_15192 _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (h_step_hyp_25710 _ (h_step_hyp_15192 _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h_det_hyp_18 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (h_det_hyp_84 z) := by
    intro z hz
    have h_deriv_hyp_30 : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [matrix_det_eq_lem_356, h_deriv_hyp_30]
    rfl
  have sumDef_264 : ∀ z, mvpolyPolyDef_400 hM m s τ σ ε z =
      mvpolyPolyDef_1036 s τ σ ε ρ ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) z * h_det_hyp_84 z :=
    fun z => rfl
  have h_mem_hyp_4368 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [h_det_hyp_18 z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in IsMatrixAbsMatrixExistsPred2 τ M, (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in PolynomialRingsNs498, (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self val_fld_2864)).symm
    _ = ∫⁻ z in PolynomialRingsNs498, A.indicator (fun z => (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun h_measurable_hyp_22 fun z hz => ?_
        by_cases h_mem_hyp_1534 : z ∈ A
        · rw [Set.indicator_of_mem h_mem_hyp_1534]
        · rw [Set.indicator_of_notMem h_mem_hyp_1534]
          have h0 : h_det_hyp_84 z = 0 := by
            by_contra h
            exact h_mem_hyp_1534 ⟨hz, h⟩
          rw [sumDef_264, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator h_measurable_hyp_14 _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖mvpolyPolyDef_1036 s τ σ ε ρ ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun h_measurable_hyp_14 fun z hz => ?_
        rw [h_det_hyp_18 z hz, key, ← sumDef_264]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖mvpolyPolyDef_1036 s τ σ ε ρ ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      matrix_linear_mem_of_measurable_det_lem volume h_measurable_hyp_14 hfd h_mem_hyp_4368 _
    _ ≤ m.IsCoeffNormSumEqPred s := by
      unfold AbelianHeightsNs168.IsCoeffNormSumEqPred
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end Arithmetic2.AbelianHeights.ConvexMeasureRealizeNs
