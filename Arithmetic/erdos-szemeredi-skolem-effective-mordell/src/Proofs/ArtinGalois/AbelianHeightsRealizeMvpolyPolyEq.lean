module
public import Proofs.AbelianHeights.MatrixAbsMatrix
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs
import Proofs.MatrixLinear.MatrixLinearNs1974MatrixLinearAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1518Matrix738
import Proofs.ConvexMeasure.ConvexMeasureRealizeNsRealizeMvpolyPolyEq

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory MvPolynomial MatrixLinearAnalyticNs Filter Topology MatrixLinearNs1974
  ConvexMeasureNs1518 ConvexMeasureRealizeNs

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

private theorem diff_deriv_eq_of_mvpoly_poly_lem (hτ : Siegel τ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (mvpolyPolyDef_88 s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyPolyDef_88 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvpolyPolyDef_88]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvpolyPolyDef_88 s τ σ ε (p + q) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z + mvpolyPolyDef_88 s τ σ ε q z :=
      funext fun z => polynomial_rings_eq_of_mvpoly_poly_lem_1056 p q z
    have e : (fun z => fderiv ℂ (mvpolyPolyDef_88 s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (mvpolyPolyDef_88 s τ σ ε p) z v +
          fderiv ℂ (mvpolyPolyDef_88 s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (diff_prop_of_mvpoly_poly_lem_2 hτ p z)
        (diff_prop_of_mvpoly_poly_lem_2 hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => matrixDef_362 M τ z (σ c) :=
      diff_eq_lem_16 hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * matrixDef_362 M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : mvpolyPolyDef_88 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z * (ε c * matrixDef_362 M τ z (σ c)) := by
      funext z
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114]
      simp [mvpolyPolyDef_88]
    have e : (fun z => fderiv ℂ (mvpolyPolyDef_88 s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => matrixDef_362 M τ w (σ c)) z v) +
          ε c * matrixDef_362 M τ z (σ c) * fderiv ℂ (mvpolyPolyDef_88 s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (diff_prop_of_mvpoly_poly_lem_2 hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((diff_prop_of_mvpoly_poly_lem_2 hτ p).mul
      ((differentiable_const _).mul (diff_deriv_eq_of_matrix_lem hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem matrix_linear_exists_of_mvpoly_poly_lem_78
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P ≠ 0) :
    ∃ z, mvpolyPolyDef_88 s τ σ ε P z ≠ 0 := by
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

private theorem complex_analytic_ne_zero_of_mvpoly_poly_lem_4 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvpolyPolyDef_88 s τ σ ε P z ≠ 0 :=
  convex_measure_ne_zero_of_diff_lem_2 (diff_prop_of_mvpoly_poly_lem_2 hτ P)
    (matrix_linear_exists_of_mvpoly_poly_lem_78 det_exists_lem_30 h)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1020
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z = mvpolyPolyDef_88 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_62 det_exists_lem_30 h0 z
  simp only [mvpolyPolyDef_88, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def ArtinGaloisRealizeNs (d : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, matrixDef_362 M τ w c = E * matrixDef_362 M τ z c) →
    mvpolyPolyDef_88 s τ σ ε P w = E ^ d * mvpolyPolyDef_88 s τ σ ε P z

private theorem mvpoly_poly_eq_lem_2468 (a : L) : ArtinGaloisRealizeNs s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [mvpolyPolyDef_88]

private theorem mvpoly_poly_eq_lem_1378 : ArtinGaloisRealizeNs s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [mvpolyPolyDef_88]

private theorem mvpoly_poly_prop_lem_18 (d : ℕ) :
    ArtinGaloisRealizeNs s τ σ ε d (0 : MvPolynomial (CoreArithmeticNs3768 g M) L) :=
  fun z w E _ => by simp [mvpolyPolyDef_88]

private theorem mvpoly_poly_prop_lem_284 (c : CoreArithmeticNs3768 g M) :
    ArtinGaloisRealizeNs s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [mvpolyPolyDef_88, eval₂_X, hE]; ring

private theorem ArtinGaloisRealizeNs.mul {d d' : ℕ} {P P' : MvPolynomial (CoreArithmeticNs3768 g M) L}
    (h : ArtinGaloisRealizeNs s τ σ ε d P) (h' : ArtinGaloisRealizeNs s τ σ ε d' P') :
    ArtinGaloisRealizeNs s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114, h z w E hE, h' z w E hE]
  ring

private theorem ArtinGaloisRealizeNs.add {d : ℕ} {P P' : MvPolynomial (CoreArithmeticNs3768 g M) L}
    (h : ArtinGaloisRealizeNs s τ σ ε d P) (h' : ArtinGaloisRealizeNs s τ σ ε d P') :
    ArtinGaloisRealizeNs s τ σ ε d (P + P') := fun z w E hE => by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1056, polynomial_rings_eq_of_mvpoly_poly_lem_1056, h z w E hE, h' z w E hE]
  ring

private theorem mvpoly_poly_exists_lem_70 (hM : 0 < M) (k : mvpolyPolyDef_804 hM ρ) :
    ∃ (A B : MvPolynomial (CoreArithmeticNs3768 g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      ArtinGaloisRealizeNs s τ σ ε d A ∧ ArtinGaloisRealizeNs s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], mvpoly_poly_prop_lem_18 0, mvpoly_poly_eq_lem_1378⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, mvpoly_poly_prop_lem_284 c, mvpoly_poly_prop_lem_284 _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, mvpoly_poly_eq_lem_2468 x, mvpoly_poly_eq_lem_1378⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_step_hyp_9322⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, h_le_hyp_5894⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, h_step_hyp_9322.mul h_le_hyp_5894⟩
    refine (hP1.mul h_le_hyp_5894).add ?_
    rw [add_comm]
    exact hP2.mul h_step_hyp_9322
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_step_hyp_9322⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], mvpoly_poly_prop_lem_18 0, mvpoly_poly_eq_lem_1378⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], h_step_hyp_9322, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_step_hyp_9322⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, h_le_hyp_5894⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, h_step_hyp_9322.mul h_le_hyp_5894⟩

private theorem mvpoly_poly_ne_zero_lem_12 (hM : 0 < M) (k : mvpolyPolyDef_804 hM ρ) :
    ∃ A B : MvPolynomial (CoreArithmeticNs3768 g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      mvpolyPolyDef_1036 s τ σ ε ρ (k : F) =
        fun z => mvpolyPolyDef_88 s τ σ ε A z / mvpolyPolyDef_88 s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := mvpoly_poly_exists_lem_70 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [mvpolyPolyDef_1036, dite_eq_left_of_eq_true (eq_true hex)]

private theorem artin_galois_eq_lem_7342 (hM : 0 < M) (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) (k : mvpolyPolyDef_804 hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => mvpolyPolyDef_1036 s τ σ ε ρ (k : F) (w + IsMvpolyPolyMatrixLtPred12 τ M p q)) =ᶠ[𝓝 z]
      mvpolyPolyDef_1036 s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, h_eq_hyp_9734⟩ :=
    mvpoly_poly_ne_zero_lem_12 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    mvpoly_poly_exists_lem_70 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := IsMvpolyPolyMatrixLtPred12 τ M p q
  have h_step_hyp_10702 : ∀ w, mvpolyPolyDef_88 s τ σ ε P w * mvpolyPolyDef_88 s τ σ ε B w =
      mvpolyPolyDef_88 s τ σ ε A w * mvpolyPolyDef_88 s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_1020 det_exists_lem_30 h1 w
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114] at h2
  have h_step_hyp_19510 := diff_prop_of_mvpoly_poly_lem_2 (s := s) (σ := σ) (ε := ε) hτ Q
  have h_step_hyp_16512 := diff_prop_of_mvpoly_poly_lem_2 (s := s) (σ := σ) (ε := ε) hτ B
  have h_diff_hyp_30 : Differentiable ℂ (mvpolyPolyDef_88 s τ σ ε Q ∘ fun z => z + v) :=
    h_step_hyp_19510.comp (differentiable_id.add_const v)
  have h_eq_hyp_7032 : ∀ᵐ z, mvpolyPolyDef_88 s τ σ ε Q (z + v) ≠ 0 := by
    refine convex_measure_ne_zero_of_diff_lem_2 h_diff_hyp_30 ?_
    obtain ⟨z, hz⟩ := matrix_linear_exists_of_mvpoly_poly_lem_78 det_exists_lem_30 hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hQ, h_eq_hyp_7032,
    complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hB] with z matrix_linear_eq_lem_13028 hz2 hz3
  have hU : IsOpen ({w | mvpolyPolyDef_88 s τ σ ε Q w ≠ 0} ∩
      ({w | mvpolyPolyDef_88 s τ σ ε Q (w + v) ≠ 0} ∩ {w | mvpolyPolyDef_88 s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun h_step_hyp_19510.continuous continuous_const).inter
      ((isOpen_ne_fun h_diff_hyp_30.continuous continuous_const).inter
        (isOpen_ne_fun h_step_hyp_16512.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨matrix_linear_eq_lem_13028, hz2, hz3⟩] with w hw
  obtain ⟨hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ := hw
  obtain ⟨E, hE, h_closed_hyp_24⟩ := convex_measure_eq_of_matrix_lem_102 hτ.1 hM p q w
  have h_eq_hyp_822 := hA w (w + v) E h_closed_hyp_24
  have h_mem_hyp_2510 := hBs w (w + v) E h_closed_hyp_24
  have h_tot_deg_le_hyp_34 : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [h_eq_hyp_9734]
  simp only
  rw [div_eq_div_iff core_arithmetic_exists_lem_718 hw1]
  have c1 := h_step_hyp_10702 w
  have c2 := h_step_hyp_10702 (w + v)
  rw [h_eq_hyp_822, h_mem_hyp_2510] at c2
  apply mul_left_cancel₀ (mul_ne_zero h_tot_deg_le_hyp_34 h_le_hyp_7358)
  linear_combination (mvpolyPolyDef_88 s τ σ ε Q w) * c2 -
    (E ^ d * mvpolyPolyDef_88 s τ σ ε Q (w + v)) * c1

end Realize

private theorem deriv_eq_of_diff_lem_20 {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem diff_prod_mem_lem_2 {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem diff_det_eq_of_matrix_lem {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (diff_prod_mem_lem_2 Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem artin_galois_eq_lem_4254 : IsMvpolyPolyMatrixExistsPred16 := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ det_exists_lem_30 hsep hreg
  choose A B hB hk h_eq_hyp_9734 using fun k : mvpolyPolyDef_804 hM ρ =>
    mvpoly_poly_ne_zero_lem_12 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := mvpolyPolyDef_88 s τ σ ε
  have h_step_hyp_26526 : ∀ P, Differentiable ℂ (T P) := fun P => diff_prop_of_mvpoly_poly_lem_2 hτ P
  let f : mvpolyPolyDef_804 hM ρ := m.coeff
  let x : Fin g → mvpolyPolyDef_804 hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let MatrixLinearNs1132 : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let TensorLiouvilleNs94 : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have h_eq_hyp_4996 : Differentiable ℂ MatrixLinearNs1132 := (h_step_hyp_26526 _).mul (diff_det_eq_of_matrix_lem fun j k =>
    ((diff_deriv_eq_of_mvpoly_poly_lem hτ _ _).mul (h_step_hyp_26526 _)).sub
      ((h_step_hyp_26526 _).mul (diff_deriv_eq_of_mvpoly_poly_lem hτ _ _)))
  have h_step_hyp_19510 : Differentiable ℂ TensorLiouvilleNs94 :=
    (h_step_hyp_26526 _).mul (diff_prod_mem_lem_2 Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (h_step_hyp_26526 _).pow 2)
  have h_step_hyp_58940 : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 (hB f)).and
      (ae_all_iff.2 fun j => complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 (hB (x j)))
  have h_eq_hyp_8974 : ∀ᵐ z, TensorLiouvilleNs94 z ≠ 0 ∧ mvpolyPolyDef_400 hM m s τ σ ε z = MatrixLinearNs1132 z / TensorLiouvilleNs94 z := by
    filter_upwards [h_step_hyp_58940] with z hz
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 mvpoly_poly_tot_deg_le_lem_206, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (mvpolyPolyDef_1036 s τ σ ε ρ ((x j : mvpolyPolyDef_804 hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [h_eq_hyp_9734 (x j), mul_comm (T (B (x j)) z ^ 2),
        deriv_eq_of_diff_lem_20 (h_step_hyp_26526 _) (h_step_hyp_26526 _) (hz.2 j)]
    have sumDef_264 : mvpolyPolyDef_400 hM m s τ σ ε z =
        mvpolyPolyDef_1036 s τ σ ε ρ ((f : mvpolyPolyDef_804 hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (mvpolyPolyDef_1036 s τ σ ε ρ ((x j : mvpolyPolyDef_804 hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (mvpolyPolyDef_1036 s τ σ ε ρ ((x j : mvpolyPolyDef_804 hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (mvpolyPolyDef_1036 s τ σ ε ρ ((x j : mvpolyPolyDef_804 hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [MatrixLinearNs1132, TensorLiouvilleNs94]
    rw [sumDef_264, hDz, diff_det_eq_of_matrix_lem_6, h_eq_hyp_9734 f]
    have hp := mvpoly_poly_tot_deg_le_lem_206
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, mvpolyPolyDef_400 hM m s τ σ ε (z + IsMvpolyPolyMatrixLtPred12 τ M p q) =
      mvpolyPolyDef_400 hM m s τ σ ε z := by
    intro p q
    filter_upwards [artin_galois_eq_lem_7342 hM hτ det_exists_lem_30 f p q,
      ae_all_iff.2 fun j => artin_galois_eq_lem_7342 hM hτ det_exists_lem_30 (x j) p q]
      with z hz h_step_hyp_364
    simp only [mvpolyPolyDef_400]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (h_step_hyp_364 j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, TensorLiouvilleNs94 z ≠ 0 ∧ TensorLiouvilleNs94 (z + IsMvpolyPolyMatrixLtPred12 τ M p q) ≠ 0 ∧
      MatrixLinearNs1132 (z + IsMvpolyPolyMatrixLtPred12 τ M p q) / TensorLiouvilleNs94 (z + IsMvpolyPolyMatrixLtPred12 τ M p q) =
        MatrixLinearNs1132 z / TensorLiouvilleNs94 z := by
    intro p q
    have matrix_linear_mem_lem_1702 := (measurePreserving_add_right volume
      (IsMvpolyPolyMatrixLtPred12 τ M p q)).quasiMeasurePreserving.ae h_eq_hyp_8974
    filter_upwards [h_eq_hyp_8974, matrix_linear_mem_lem_1702, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨MatrixLinearNs1132, TensorLiouvilleNs94, h_eq_hyp_4996, h_step_hyp_19510, h_eq_hyp_8974.mono fun z hz => hz.1, h_eq_hyp_8974.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine integral_lt_of_compact_matrix_lem hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in IsMatrixAbsMatrixExistsPred2 τ M, (‖MatrixLinearNs1132 z / TensorLiouvilleNs94 z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in IsMatrixAbsMatrixExistsPred2 τ M, (‖mvpolyPolyDef_400 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (h_eq_hyp_8974.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.IsCoeffNormSumEqPred s := norm_integral_le_of_mvpoly_poly_lem hM m hτ det_exists_lem_30 hsep
      _ < ⊤ := (hreg s).2

end Arithmetic2.AbelianHeights
