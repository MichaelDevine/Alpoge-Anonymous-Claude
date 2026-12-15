import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Proofs.ComplexAnalytic.TorusFourierNs22ComplexAnalyticExists

namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem abs_ne_zero_lem_76 (h : ComplexAnalyticNs12 Ω) {k : ℝ} {F : MatrixStruct42 n →
    ℂ} (hF : ComplexAnalyticNs112 Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨f, hf, e⟩ := hF
  have linear_recurrence_eq_lem_96 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (abs_ne_zero_of_diff_lem_2 hf linear_recurrence_eq_lem_96).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, torus_fourier_ne_zero_lem_2, hP]

theorem abs_ne_zero_lem_312 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 n) :
    IsOpen {x | matrixDef_518 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.complex_analytic_prop_lem_72.cont_eq_lem_16.comp (by fun_prop)) continuous_const

theorem abs_ne_zero_lem_232 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 n) :
    Dense {x | matrixDef_518 Ω (a + x) ≠ 0} :=
  (abs_ne_zero_lem_76 h h.complex_analytic_prop_lem_72
    h.complex_analytic_ne_zero_lem_10).preimage (Homeomorph.addLeft a).isOpenMap

theorem ComplexAnalyticNs12.complex_analytic_ne_zero_lem_2 (h : ComplexAnalyticNs12 Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : MatrixStruct42 n) : combinatoricsGraphDef_348 m Ω a ≠ 0 := by
  intro core_arithmetic_eq_lem_15176
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ :=
    ((abs_ne_zero_lem_232 h y).inter_of_isOpen_left (abs_ne_zero_lem_232 h (-y))
    (abs_ne_zero_lem_312 h y)).nonempty
  obtain ⟨e, he⟩ := sum_eq_lem_1008 h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [core_arithmetic_eq_lem_15176, ← hy] at this
  have wittMvpolyPolyDef_84 : matrixDef_518 Ω (y + -u) ≠ 0 := by
    rw [← complex_analytic_eq_lem_130, show -(y + -u) = -y + u by abel]
    exact core_arithmetic_eq_lem_20322
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) wittMvpolyPolyDef_84) wittMvpolyPolyDef_84 this.symm

omit [Fintype n] in
theorem complex_analytic_eq_lem_194 (i : n) :
    wittSubspaceDef_170 (Pi.single i 1, 0) = ((Pi.single i 1, 0) : MatrixStruct42 n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [wittSubspaceDef_170]
    · simp [wittSubspaceDef_170, e]
  · simp [wittSubspaceDef_170]

omit [Fintype n] in
theorem complex_analytic_eq_lem_572 (i : n) :
    wittSubspaceDef_170 (0, Pi.single i 1) = ((0, Pi.single i 1) : MatrixStruct42 n) := by
  ext j
  · simp [wittSubspaceDef_170]
  · by_cases e : j = i
    · subst e; simp [wittSubspaceDef_170]
    · simp [wittSubspaceDef_170, e]

theorem complex_analytic_eq_zero_lem_26 {N : MatrixStruct42 n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (wittSubspaceDef_170 l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [complex_analytic_eq_lem_194] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [complex_analytic_eq_lem_572] using hN (0, Pi.single i 1)

theorem norm_exists_lem_14 (r : ℝ) : ‖wittSubspaceDef_304 r‖ = 1 := by
  rw [wittSubspaceDef_304, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem complex_analytic_eq_lem_766 {r : ℝ} (h : wittSubspaceDef_304 ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem complex_analytic_eq_lem_72 (h : ComplexAnalyticNs12 Ω) (a w : MatrixStruct42 n) (l : (n →
    ℤ) × (n → ℤ)) :
    complex_analytic_prop_lem_48 1 a (matrixDef_518 Ω) (w + wittSubspaceDef_170 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * wittSubspaceDef_304
      (-(wittSubspaceDef_82 (wittSubspaceDef_170 l) w : ℝ)) *
      wittSubspaceDef_304 ((2 * wittSubspaceDef_82 a (wittSubspaceDef_170 l) : ℝ) : ℂ) * complex_analytic_prop_lem_48 1 a
        (matrixDef_518 Ω) w := by
  simp only [complex_analytic_prop_lem_48, add_right_comm w (wittSubspaceDef_170 l), complex_analytic_eq_lem_534 h]
  have e : wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 a (w + wittSubspaceDef_170 l)) * wittSubspaceDef_304
    (-(wittSubspaceDef_82 (wittSubspaceDef_170 l) (w + a) : ℝ)) =
      wittSubspaceDef_304 (-(wittSubspaceDef_82 (wittSubspaceDef_170 l) w : ℝ)) * wittSubspaceDef_304
        ((2 * wittSubspaceDef_82 a (wittSubspaceDef_170 l) : ℝ) : ℂ) * wittSubspaceDef_304
        ((1 : ℝ) * wittSubspaceDef_82 a w) := by
    rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 1
    rw [complex_analytic_eq_lem_120, complex_analytic_eq_lem_120, complex_analytic_eq_lem_500 (wittSubspaceDef_170 l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * matrixDef_518 Ω (w + a)) * e

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_736 (a : MatrixStruct42 n) {x y z w : MatrixStruct42 n}
    (hs : x + y + z + w = 0) :
    complex_analytic_prop_lem_48 1 a (matrixDef_518 Ω) x * complex_analytic_prop_lem_48 1 a (matrixDef_518 Ω) y * complex_analytic_prop_lem_48 1 a
      (matrixDef_518 Ω) z * complex_analytic_prop_lem_48 1 a (matrixDef_518 Ω) w =
      matrixDef_518 Ω (a + x) * matrixDef_518 Ω (a + y) * matrixDef_518 Ω (a + z) * matrixDef_518 Ω (a + w) := by
  have e : wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 a x) * wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 a y) * wittSubspaceDef_304
    ((1 : ℝ) * wittSubspaceDef_82 a z) *
      wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← complex_analytic_eq_lem_120, ← complex_analytic_eq_lem_120, ← complex_analytic_eq_lem_120, hs, complex_analytic_eq_zero_lem_40]
    simp [matrix_linear_ne_zero_lem_794]
  simp only [complex_analytic_prop_lem_48, add_comm _ a]
  linear_combination (matrixDef_518 Ω (a + x) * matrixDef_518 Ω (a + y) * matrixDef_518 Ω (a + z) * matrixDef_518 Ω
    (a + w)) * e

theorem ComplexAnalyticNs12.complex_analytic_exists_lem_4 (h : ComplexAnalyticNs12 Ω)
    {a a' : MatrixStruct42 n} {c : ℂ} (k : combinatoricsGraphDef_348 2 Ω a = c • combinatoricsGraphDef_348 2 Ω a') :
    ∃ l, a = a' + wittSubspaceDef_170 l := by
  classical
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.complex_analytic_ne_zero_lem_2 even_two two_ne_zero a (by simpa using k)
  set F := complex_analytic_prop_lem_48 1 a (matrixDef_518 Ω) with hF
  set G := complex_analytic_prop_lem_48 1 a' (matrixDef_518 Ω) with hG
  set S : Set (MatrixStruct42 n) :=
    {x | matrixDef_518 Ω (a + x) ≠ 0} ∩ {x | matrixDef_518 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (abs_ne_zero_lem_312 h a).inter (abs_ne_zero_lem_312 h a')
  have hd : Dense S :=
    (abs_ne_zero_lem_232 h a).inter_of_isOpen_left (abs_ne_zero_lem_232 h a')
    (abs_ne_zero_lem_312 h a)
  have artinGaloisDef_144 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (torus_fourier_ne_zero_lem_2 _) (by rw [add_comm]; exact hx.1)
  have MatrixLinearNs1222 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (torus_fourier_ne_zero_lem_2 _) (by rw [add_comm]; exact hx.2)
  let r : MatrixStruct42 n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (artinGaloisDef_144 x hx) (MatrixLinearNs1222 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    complex_analytic_exists_lem_78 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := sum_eq_lem_1008 h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← complex_analytic_eq_lem_736 _ hs] at e1 e2
    have matrix_linear_eq_lem_9940 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := MatrixLinearNs1222 x hx
    have := MatrixLinearNs1222 y hy
    have := MatrixLinearNs1222 z hz
    have := MatrixLinearNs1222 w hw
    field_simp
    linear_combination matrix_linear_eq_lem_9940)
  let X : MatrixStruct42 n → ℂ := fun x => χ x
  have MatrixLinearNs766 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have matrixDef_688 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have PureShimura : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have PolynomialRingsNs1846 : X 0 = 1 := by
    have := matrixDef_688 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (MatrixLinearNs766 0)
  obtain ⟨f, hf, coreArithmeticDef_570⟩ := h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h a
  obtain ⟨g, hg, eg⟩ := h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have matrixLinearDef_936 : g (P w) ≠ 0 := by
      have := MatrixLinearNs1222 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv matrixLinearDef_936)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [PureShimura _ hz, hF, hG, coreArithmeticDef_570, eg, mul_div_mul_left _ _ (torus_fourier_ne_zero_lem_2 _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← matrixDef_688, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have h_cont_hyp_182 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have prop_fld_274 : ∀ l,
    X (wittSubspaceDef_170 l) = wittSubspaceDef_304 ((2 * wittSubspaceDef_82 (a - a') (wittSubspaceDef_170 l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (wittSubspaceDef_170 l)).isOpenMap) ho).nonempty
    have e1 := PureShimura _ core_arithmetic_eq_lem_20322
    simp only [Homeomorph.coe_addRight] at e1
    rw [matrixDef_688, PureShimura _ u1, hF, hG, complex_analytic_eq_lem_72 h, complex_analytic_eq_lem_72 h,
      ← hF, ← hG] at e1
    have e2 : wittSubspaceDef_304 ((2 * wittSubspaceDef_82 a (wittSubspaceDef_170 l) : ℝ) : ℂ) =
        wittSubspaceDef_304 ((2 * wittSubspaceDef_82 (a - a') (wittSubspaceDef_170 l) : ℝ) : ℂ) * wittSubspaceDef_304
          ((2 * wittSubspaceDef_82 a' (wittSubspaceDef_170 l) : ℝ) : ℂ) := by
      rw [← matrix_linear_eq_lem_13108, ← ofReal_add, ← mul_add, ← complex_analytic_eq_lem_794, sub_add_cancel]
    rw [e2] at e1
    have := artinGaloisDef_144 u u1
    have := MatrixLinearNs1222 u u1
    have := C.ne_zero
    have := torus_fourier_ne_zero_lem_2 (-(wittSubspaceDef_82 (wittSubspaceDef_170 l) u : ℝ))
    have := torus_fourier_ne_zero_lem_2 ((2 * wittSubspaceDef_82 a' (wittSubspaceDef_170 l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : MatrixStruct42 n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [matrixDef_688, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (MatrixLinearNs766 x)) (norm_ne_zero_iff.2 (MatrixLinearNs766 y))]
  have ArtinGaloisNs452 : Continuous N := h_cont_hyp_182.norm.log fun x => norm_ne_zero_iff.2 (MatrixLinearNs766 x)
  have MatrixLinearNs996 := complex_analytic_eq_zero_lem_26 (N := (N.toRealLinearMap ArtinGaloisNs452 : MatrixStruct42 n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (wittSubspaceDef_170 l)‖ = 0
    rw [prop_fld_274, norm_exists_lem_14, Real.log_one]
  have AlgClosureLoc4 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun MatrixLinearNs996 x
    rw [← Real.exp_log (norm_pos_iff.2 (MatrixLinearNs766 x)), this, Real.exp_zero]
  have h_step_hyp_12612 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [AlgClosureLoc4])) (P x) (P 0)
    simpa [PolynomialRingsNs1846] using this
  have I : ∀ l, ∃ k : ℤ, wittSubspaceDef_82 (a - a') (wittSubspaceDef_170 l) = k :=
    fun l => complex_analytic_eq_lem_766 (by rw [← prop_fld_274, h_step_hyp_12612])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [complex_analytic_eq_lem_572] at this
    simp [wittSubspaceDef_82] at this
    simp only [wittSubspaceDef_170, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [complex_analytic_eq_lem_194] at this
    simp [wittSubspaceDef_82] at this
    simp only [wittSubspaceDef_170, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem analytic_prop_lem (h : ComplexAnalyticNs12 Ω) :
    AnalyticOnNhd ℂ (matrixSumMatrixDef_28 Ω) Set.univ :=
  analytic_eq_of_diff_on_diff_lem (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem sum_eq_lem_1610 (h : ComplexAnalyticNs12 Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : CoreArithmeticStruct10 n 2 → ℂ, ∀ z, ∑ i, e i * matrixDef_642 2 Ω z i =
      matrixSumMatrixDef_28 Ω (z + a) * matrixSumMatrixDef_28 Ω (z + b) * matrixSumMatrixDef_28 Ω (z + c) * matrixSumMatrixDef_28 Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := sum_eq_lem_1008 h even_two two_ne_zero hs'
  set K := wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ P a + matrixDef_856 b.1 ⬝ᵥ P b + matrixDef_856 c.1 ⬝ᵥ P c +
    matrixDef_856 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := torus_fourier_ne_zero_lem_2 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.complex_analytic_eq_lem_366, matrixDef_518, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    matrix_linear_eq_lem_12696] at e1
  have e2 : wittSubspaceDef_304 ((matrixDef_856 x.1 + matrixDef_856 a.1) ⬝ᵥ (P x + P a)) * wittSubspaceDef_304
    ((matrixDef_856 x.1 + matrixDef_856 b.1) ⬝ᵥ (P x + P b)) *
      wittSubspaceDef_304 ((matrixDef_856 x.1 + matrixDef_856 c.1) ⬝ᵥ (P x + P c)) * wittSubspaceDef_304
        ((matrixDef_856 x.1 + matrixDef_856 d.1) ⬝ᵥ (P x + P d)) =
      wittSubspaceDef_304 (2 ^ 2 * (matrixDef_856 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 1
    have s1 : matrixDef_856 x.1 ⬝ᵥ P a + matrixDef_856 x.1 ⬝ᵥ P b + matrixDef_856 x.1 ⬝ᵥ P c +
      matrixDef_856 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : matrixDef_856 a.1 ⬝ᵥ P x + matrixDef_856 b.1 ⬝ᵥ P x + matrixDef_856 c.1 ⬝ᵥ P x +
      matrixDef_856 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← matrix_linear_eq_lem_12696,
        ← matrix_linear_eq_lem_12696,
        ← matrix_linear_eq_lem_12696, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [matrixDef_856, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have PolynomialRingsNs1206 := torus_fourier_ne_zero_lem_2 (2 ^ 2 * (matrixDef_856 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero PolynomialRingsNs1206 K0)
  have matrix_linear_eq_lem_9940 : wittSubspaceDef_304 (2 ^ 2 * (matrixDef_856 x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * matrixDef_642 2 Ω (P x) i =
      ∑ i, e i * (wittSubspaceDef_304 (2 ^ 2 * (matrixDef_856 x.1 ⬝ᵥ P x)) * matrixDef_642 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [matrix_linear_eq_lem_9940, e1, ← e2]
  ring

theorem complex_analytic_ne_zero_lem_62 (h : ComplexAnalyticNs12 Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    matrixSumMatrixDef_28 Ω (z + matrixDef_640 Ω (wittSubspaceDef_170 l)) = κ * wittSubspaceDef_304
      (-2 * (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ z)) * matrixSumMatrixDef_28 Ω z := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * wittSubspaceDef_304 (-(matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ P
    (wittSubspaceDef_170 l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (torus_fourier_ne_zero_lem_2 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := complex_analytic_eq_lem_534 h l x
  generalize wittSubspaceDef_170 l = y at e1 ⊢
  simp only [matrixDef_518, ← hP, map_add, Prod.fst_add, matrix_linear_eq_lem_12696] at e1
  have s : matrixDef_856 x.1 ⬝ᵥ P y = matrixDef_856 y.1 ⬝ᵥ P x - (wittSubspaceDef_82 y x : ℝ) := by
    have : matrixDef_856 x.1 ⬝ᵥ Ω *ᵥ matrixDef_856 y.1 = matrixDef_856 y.1 ⬝ᵥ Ω *ᵥ matrixDef_856
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, matrixDef_856 u ⬝ᵥ matrixDef_856 v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [matrixDef_856, dotProduct]
    simp only [hP, matrixDef_640, dotProduct_add, this, c1, wittSubspaceDef_82]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : wittSubspaceDef_304 ((matrixDef_856 x.1 + matrixDef_856 y.1) ⬝ᵥ (P x + P y)) * wittSubspaceDef_304
    (-(matrixDef_856 y.1 ⬝ᵥ P y)) *
      wittSubspaceDef_304 (-2 * (matrixDef_856 y.1 ⬝ᵥ P x)) = wittSubspaceDef_304 (-(wittSubspaceDef_82 y x : ℝ)) * wittSubspaceDef_304
        (matrixDef_856 x.1 ⬝ᵥ P x) := by
    rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (torus_fourier_ne_zero_lem_2 ((matrixDef_856 x.1 + matrixDef_856 y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * matrixSumMatrixDef_28 Ω (P x)) * e2

omit [DecidableEq n] in
theorem has_deriv_deriv_eq_of_diff_lem {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem ComplexAnalyticNs12.complex_analytic_eq_zero_of_deriv_lem_2 (h : ComplexAnalyticNs12 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (matrixDef_642 2 Ω) z t = c • matrixDef_642 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have matrix_linear_eq_lem_6810 := analytic_prop_lem h
  have prop_fld_2294 : Differentiable ℂ (matrixSumMatrixDef_28 Ω) := differentiableOn_univ.1 matrix_linear_eq_lem_6810.differentiableOn
  have val_iff_lem_160 : Differentiable ℂ (matrixDef_642 2 Ω) := differentiableOn_univ.1
    (analytic_eq_of_diff_on_diff_lem_4 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (matrixSumMatrixDef_28 Ω) w t
  have core_arithmetic_lt_lem_528 : Differentiable ℂ D :=
    (differentiableOn_univ.1 matrix_linear_eq_lem_6810.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have core_arithmetic_exists_lem_50 : matrixSumMatrixDef_28 Ω ≠ 0 :=
    fun e => h.complex_analytic_ne_zero_lem_10 (funext fun a => by simp [matrixDef_518, e])
  have hd := abs_ne_zero_of_diff_lem_2 prop_fld_2294 core_arithmetic_exists_lem_50
  have ho : IsOpen {w | matrixSumMatrixDef_28 Ω w ≠ 0} := isOpen_ne_fun prop_fld_2294.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := complex_analytic_exists_lem_78 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / matrixSumMatrixDef_28 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      sum_eq_lem_1610 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((has_deriv_deriv_eq_of_diff_lem prop_fld_2294 z (x - z) t).fun_mul (has_deriv_deriv_eq_of_diff_lem prop_fld_2294 z
      (y - z) t)).fun_mul
      (has_deriv_deriv_eq_of_diff_lem prop_fld_2294 z (u - z) t)).fun_mul (has_deriv_deriv_eq_of_diff_lem prop_fld_2294 z (w - z) t)
    have sqrtNormIntegralDef := has_deriv_deriv_eq_of_diff_lem val_iff_lem_160 z 0 t
    simp only [add_zero, k] at sqrtNormIntegralDef
    have core_arithmetic_le_lem_1308 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 sqrtNormIntegralDef i).const_mul (e i)
    simp only [he] at core_arithmetic_le_lem_1308
    have core_arithmetic_le_lem_2090 := l1.unique core_arithmetic_le_lem_1308
    have core_arithmetic_le_lem_6338 : ∑ i, e i * (c • matrixDef_642 2 Ω z) i = c * ∑ i,
      e i * matrixDef_642 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [core_arithmetic_le_lem_6338, he] at core_arithmetic_le_lem_2090
    simp only [zero_smul, add_zero, add_sub_cancel] at core_arithmetic_le_lem_2090
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : matrixSumMatrixDef_28 Ω x ≠ 0 := hx
    have hy' : matrixSumMatrixDef_28 Ω y ≠ 0 := hy
    have hu' : matrixSumMatrixDef_28 Ω u ≠ 0 := hu
    have hw' : matrixSumMatrixDef_28 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination core_arithmetic_le_lem_2090)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have CombinatoricsGraphNs734 : ∀ w, matrixSumMatrixDef_28 Ω w ≠ 0 → N w = D w / matrixSumMatrixDef_28 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (matrixSumMatrixDef_28 Ω w)⁻¹ - C.toAdd) w :=
      ((core_arithmetic_lt_lem_528 _).mul ((prop_fld_2294 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [CombinatoricsGraphNs734 x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have val_fld_682 : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have ArtinGaloisNs2240 : ∀ l, N (matrixDef_640 Ω (wittSubspaceDef_170 l)) = Real.pi * I *
    (-2 * (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := complex_analytic_ne_zero_lem_62 h l
    have l1 := has_deriv_deriv_eq_of_diff_lem prop_fld_2294 w (matrixDef_640 Ω (wittSubspaceDef_170 l)) t
    have sqrtNormIntegralDef := has_deriv_deriv_eq_of_diff_lem prop_fld_2294 w 0 t
    simp only [add_zero] at sqrtNormIntegralDef
    have core_arithmetic_le_lem_1308 : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ t)).const_add
        (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have core_arithmetic_le_lem_2090 := (core_arithmetic_le_lem_1308.cexp.const_mul κ).fun_mul sqrtNormIntegralDef
    simp only [hκ, wittSubspaceDef_304] at l1
    have core_arithmetic_le_lem_6338 := l1.unique core_arithmetic_le_lem_2090
    simp only [zero_smul, add_zero] at core_arithmetic_le_lem_6338
    have hw' : matrixSumMatrixDef_28 Ω w ≠ 0 := hw
    have core_arithmetic_exists_lem_718 : matrixSumMatrixDef_28 Ω (w + matrixDef_640 Ω (wittSubspaceDef_170 l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_520 (torus_fourier_ne_zero_lem_2 _)) hw'
    have e1 := CombinatoricsGraphNs734 _ core_arithmetic_exists_lem_718
    rw [map_add, CombinatoricsGraphNs734 _ hw', hκ] at e1
    simp only [D, core_arithmetic_le_lem_6338, wittSubspaceDef_304] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_eq_hyp_7516 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := ArtinGaloisNs2240 (0, Pi.single i 1)
    have e : matrixDef_640 Ω (wittSubspaceDef_170 (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [complex_analytic_eq_lem_572]
      funext j
      by_cases e : j = i
      · subst e; simp [matrixDef_640, matrixDef_856, mulVec, dotProduct]
      · simp [matrixDef_640, matrixDef_856, mulVec, dotProduct, e]
    rw [e, val_fld_682, complex_analytic_eq_lem_572] at this
    simpa [matrixDef_856, dotProduct] using this
  funext i
  have := ArtinGaloisNs2240 (Pi.single i 1, 0)
  rw [val_fld_682, h_eq_hyp_7516, complex_analytic_eq_lem_194] at this
  have e : matrixDef_856 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : matrixDef_856 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [matrixDef_856]
      · simp [matrixDef_856, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ExplicitBounds.TorusFourierNs22
