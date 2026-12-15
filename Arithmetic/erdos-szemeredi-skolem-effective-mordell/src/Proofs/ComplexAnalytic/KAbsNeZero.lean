import Proofs.MatrixLinear.KArtinGaloisEq
import Proofs.ComplexAnalytic.KComplexAnalyticExists

namespace CoreArithmeticNs1168.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem abs_ne_zero_lem_126 (h : MatrixLinearNs1282 Ω) {k : ℝ} {F : V n → ℂ} (hF : ComplexAnalyticNs154 Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨f, hf, e⟩ := hF
  have linear_recurrence_eq_lem_96 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (abs_ne_zero_of_diff_lem hf linear_recurrence_eq_lem_96).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, complex_analytic_ne_zero_lem_34, hP]

theorem abs_ne_zero_lem_112 (h : MatrixLinearNs1282 Ω) (a : V n) : IsOpen {x | CoreArithmeticNs1748 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.artin_galois_prop_lem_1672.cont_eq_lem_16.comp (by fun_prop)) continuous_const

theorem abs_ne_zero_lem_146 (h : MatrixLinearNs1282 Ω) (a : V n) : Dense {x | CoreArithmeticNs1748 Ω (a + x) ≠ 0} :=
  (abs_ne_zero_lem_126 h h.artin_galois_prop_lem_1672 h.complex_analytic_ne_zero_lem_26).preimage (Homeomorph.addLeft a).isOpenMap

theorem MatrixLinearNs1282.abelian_heights_ne_zero_lem_360 (h : MatrixLinearNs1282 Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : suppCoeffDef m Ω a ≠ 0 := by
  intro core_arithmetic_eq_lem_15176
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := ((abs_ne_zero_lem_146 h y).inter_of_isOpen_left (abs_ne_zero_lem_146 h (-y))
    (abs_ne_zero_lem_112 h y)).nonempty
  obtain ⟨e, he⟩ := sum_eq_lem_1466 h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [core_arithmetic_eq_lem_15176, ← hy] at this
  have wittMvpolyPolyDef_84 : CoreArithmeticNs1748 Ω (y + -u) ≠ 0 := by
    rw [← complex_analytic_eq_lem_968, show -(y + -u) = -y + u by abel]
    exact core_arithmetic_eq_lem_20322
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) wittMvpolyPolyDef_84) wittMvpolyPolyDef_84 this.symm

omit [Fintype n] in
theorem complex_analytic_eq_lem_60 (i : n) : polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
    · simp [polynomial_rings_ne_zero_of_matrix_abs_lem, e]
  · simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

omit [Fintype n] in
theorem complex_analytic_eq_zero_lem_50 (i : n) : polynomial_rings_ne_zero_of_matrix_abs_lem (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  · by_cases e : j = i
    · subst e; simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
    · simp [polynomial_rings_ne_zero_of_matrix_abs_lem, e]

theorem norm_eq_zero_lem_8 {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [complex_analytic_eq_lem_60] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [complex_analytic_eq_zero_lem_50] using hN (0, Pi.single i 1)

theorem norm_exists_lem_112 (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem complex_analytic_eq_lem_458 {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem complex_analytic_eq_lem_326 (h : MatrixLinearNs1282 Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) (w + polynomial_rings_ne_zero_of_matrix_abs_lem l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) w : ℝ)) *
      ex ((2 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) * mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) w := by
  simp only [mvpoly_poly_eq_lem_4, add_right_comm w (polynomial_rings_ne_zero_of_matrix_abs_lem l), complex_analytic_eq_lem_492 h]
  have e : ex ((1 : ℝ) * sym a (w + polynomial_rings_ne_zero_of_matrix_abs_lem l)) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) (w + a) : ℝ)) =
      ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) w : ℝ)) * ex ((2 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32]
    congr 1
    rw [complex_analytic_eq_lem_440, complex_analytic_eq_lem_440, complex_analytic_eq_zero_lem_68 (polynomial_rings_ne_zero_of_matrix_abs_lem l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * CoreArithmeticNs1748 Ω (w + a)) * e

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_342 (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) x * mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) y * mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) z * mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) w =
      CoreArithmeticNs1748 Ω (a + x) * CoreArithmeticNs1748 Ω (a + y) * CoreArithmeticNs1748 Ω (a + z) * CoreArithmeticNs1748 Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← complex_analytic_eq_lem_440, ← complex_analytic_eq_lem_440, ← complex_analytic_eq_lem_440, hs, complex_analytic_eq_zero_lem_28]
    simp [complex_analytic_eq_lem_160]
  simp only [mvpoly_poly_eq_lem_4, add_comm _ a]
  linear_combination (CoreArithmeticNs1748 Ω (a + x) * CoreArithmeticNs1748 Ω (a + y) * CoreArithmeticNs1748 Ω (a + z) * CoreArithmeticNs1748 Ω (a + w)) * e

theorem MatrixLinearNs1282.complex_analytic_exists_lem (h : MatrixLinearNs1282 Ω) {a a' : V n} {c : ℂ} (k : suppCoeffDef 2 Ω a = c • suppCoeffDef 2 Ω a') :
    ∃ l, a = a' + polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  classical
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.abelian_heights_ne_zero_lem_360 even_two two_ne_zero a (by simpa using k)
  set F := mvpoly_poly_eq_lem_4 1 a (CoreArithmeticNs1748 Ω) with hF
  set G := mvpoly_poly_eq_lem_4 1 a' (CoreArithmeticNs1748 Ω) with hG
  set S : Set (V n) := {x | CoreArithmeticNs1748 Ω (a + x) ≠ 0} ∩ {x | CoreArithmeticNs1748 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (abs_ne_zero_lem_112 h a).inter (abs_ne_zero_lem_112 h a')
  have hd : Dense S := (abs_ne_zero_lem_146 h a).inter_of_isOpen_left (abs_ne_zero_lem_146 h a')
    (abs_ne_zero_lem_112 h a)
  have artinGaloisDef_144 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_analytic_ne_zero_lem_34 _) (by rw [add_comm]; exact hx.1)
  have MatrixLinearNs1222 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_analytic_ne_zero_lem_34 _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (artinGaloisDef_144 x hx) (MatrixLinearNs1222 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := complex_analytic_exists_lem_106 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := sum_eq_lem_1466 h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← complex_analytic_eq_lem_342 _ hs] at e1 e2
    have matrix_linear_eq_lem_9940 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := MatrixLinearNs1222 x hx
    have := MatrixLinearNs1222 y hy
    have := MatrixLinearNs1222 z hz
    have := MatrixLinearNs1222 w hw
    field_simp
    linear_combination matrix_linear_eq_lem_9940)
  let X : V n → ℂ := fun x => χ x
  have MatrixLinearNs766 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have matrixDef_688 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have PureShimura : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have PolynomialRingsNs1846 : X 0 = 1 := by
    have := matrixDef_688 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (MatrixLinearNs766 0)
  obtain ⟨f, hf, coreArithmeticDef_570⟩ := h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h a
  obtain ⟨g, hg, eg⟩ := h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h a'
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
    rw [PureShimura _ hz, hF, hG, coreArithmeticDef_570, eg, mul_div_mul_left _ _ (complex_analytic_ne_zero_lem_34 _), ← hP, P.apply_symm_apply,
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
  have prop_fld_274 : ∀ l, X (polynomial_rings_ne_zero_of_matrix_abs_lem l) = ex ((2 * sym (a - a') (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (polynomial_rings_ne_zero_of_matrix_abs_lem l)).isOpenMap) ho).nonempty
    have e1 := PureShimura _ core_arithmetic_eq_lem_20322
    simp only [Homeomorph.coe_addRight] at e1
    rw [matrixDef_688, PureShimura _ u1, hF, hG, complex_analytic_eq_lem_326 h, complex_analytic_eq_lem_326 h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) * ex ((2 * sym a' (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ) := by
      rw [← complex_analytic_ne_zero_lem_32, ← ofReal_add, ← mul_add, ← complex_analytic_eq_lem_122, sub_add_cancel]
    rw [e2] at e1
    have := artinGaloisDef_144 u u1
    have := MatrixLinearNs1222 u u1
    have := C.ne_zero
    have := complex_analytic_ne_zero_lem_34 (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) u : ℝ))
    have := complex_analytic_ne_zero_lem_34 ((2 * sym a' (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [matrixDef_688, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (MatrixLinearNs766 x)) (norm_ne_zero_iff.2 (MatrixLinearNs766 y))]
  have ArtinGaloisNs452 : Continuous N := h_cont_hyp_182.norm.log fun x => norm_ne_zero_iff.2 (MatrixLinearNs766 x)
  have MatrixLinearNs996 := norm_eq_zero_lem_8 (N := (N.toRealLinearMap ArtinGaloisNs452 : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (polynomial_rings_ne_zero_of_matrix_abs_lem l)‖ = 0
    rw [prop_fld_274, norm_exists_lem_112, Real.log_one]
  have AlgClosureLoc4 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun MatrixLinearNs996 x
    rw [← Real.exp_log (norm_pos_iff.2 (MatrixLinearNs766 x)), this, Real.exp_zero]
  have h_step_hyp_12612 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [AlgClosureLoc4])) (P x) (P 0)
    simpa [PolynomialRingsNs1846] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (polynomial_rings_ne_zero_of_matrix_abs_lem l) = k := fun l => complex_analytic_eq_lem_458 (by rw [← prop_fld_274, h_step_hyp_12612])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [complex_analytic_eq_zero_lem_50] at this
    simp [sym] at this
    simp only [polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [complex_analytic_eq_lem_60] at this
    simp [sym] at this
    simp only [polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem analytic_eq_lem_52 (a b : n → ℝ) : artinGaloisDef_132 (a + b) = artinGaloisDef_132 a + artinGaloisDef_132 b := by
  funext i; simp [artinGaloisDef_132]

theorem analytic_eq_lem_26 (h : MatrixLinearNs1282 Ω) : AnalyticOnNhd ℂ (matrixLinearDef_20 Ω) Set.univ :=
  analytic_eq_of_diff_on_diff_lem_6 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem sum_eq_lem_1658 (h : MatrixLinearNs1282 Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : MatrixLinearNs1568 n 2 → ℂ, ∀ z, ∑ i, e i * abelianHeightsDef_556 2 Ω z i =
      matrixLinearDef_20 Ω (z + a) * matrixLinearDef_20 Ω (z + b) * matrixLinearDef_20 Ω (z + c) * matrixLinearDef_20 Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := sum_eq_lem_1466 h even_two two_ne_zero hs'
  set K := ex (artinGaloisDef_132 a.1 ⬝ᵥ P a + artinGaloisDef_132 b.1 ⬝ᵥ P b + artinGaloisDef_132 c.1 ⬝ᵥ P c + artinGaloisDef_132 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := complex_analytic_ne_zero_lem_34 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.complex_analytic_eq_lem_190, CoreArithmeticNs1748, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    analytic_eq_lem_52] at e1
  have e2 : ex ((artinGaloisDef_132 x.1 + artinGaloisDef_132 a.1) ⬝ᵥ (P x + P a)) * ex ((artinGaloisDef_132 x.1 + artinGaloisDef_132 b.1) ⬝ᵥ (P x + P b)) *
      ex ((artinGaloisDef_132 x.1 + artinGaloisDef_132 c.1) ⬝ᵥ (P x + P c)) * ex ((artinGaloisDef_132 x.1 + artinGaloisDef_132 d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (artinGaloisDef_132 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32]
    congr 1
    have s1 : artinGaloisDef_132 x.1 ⬝ᵥ P a + artinGaloisDef_132 x.1 ⬝ᵥ P b + artinGaloisDef_132 x.1 ⬝ᵥ P c + artinGaloisDef_132 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : artinGaloisDef_132 a.1 ⬝ᵥ P x + artinGaloisDef_132 b.1 ⬝ᵥ P x + artinGaloisDef_132 c.1 ⬝ᵥ P x + artinGaloisDef_132 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← analytic_eq_lem_52, ← analytic_eq_lem_52,
        ← analytic_eq_lem_52, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [artinGaloisDef_132, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have PolynomialRingsNs1206 := complex_analytic_ne_zero_lem_34 (2 ^ 2 * (artinGaloisDef_132 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero PolynomialRingsNs1206 K0)
  have matrix_linear_eq_lem_9940 : ex (2 ^ 2 * (artinGaloisDef_132 x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * abelianHeightsDef_556 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (artinGaloisDef_132 x.1 ⬝ᵥ P x)) * abelianHeightsDef_556 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [matrix_linear_eq_lem_9940, e1, ← e2]
  ring

theorem complex_analytic_ne_zero_lem_66 (h : MatrixLinearNs1282 Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    matrixLinearDef_20 Ω (z + convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) = κ * ex (-2 * (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ z)) * matrixLinearDef_20 Ω z := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ P (polynomial_rings_ne_zero_of_matrix_abs_lem l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (complex_analytic_ne_zero_lem_34 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := complex_analytic_eq_lem_492 h l x
  generalize polynomial_rings_ne_zero_of_matrix_abs_lem l = y at e1 ⊢
  simp only [CoreArithmeticNs1748, ← hP, map_add, Prod.fst_add, analytic_eq_lem_52] at e1
  have s : artinGaloisDef_132 x.1 ⬝ᵥ P y = artinGaloisDef_132 y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : artinGaloisDef_132 x.1 ⬝ᵥ Ω *ᵥ artinGaloisDef_132 y.1 = artinGaloisDef_132 y.1 ⬝ᵥ Ω *ᵥ artinGaloisDef_132 x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, artinGaloisDef_132 u ⬝ᵥ artinGaloisDef_132 v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [artinGaloisDef_132, dotProduct]
    simp only [hP, convex_measure_exists_lem_240, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((artinGaloisDef_132 x.1 + artinGaloisDef_132 y.1) ⬝ᵥ (P x + P y)) * ex (-(artinGaloisDef_132 y.1 ⬝ᵥ P y)) *
      ex (-2 * (artinGaloisDef_132 y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (artinGaloisDef_132 x.1 ⬝ᵥ P x) := by
    rw [← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (complex_analytic_ne_zero_lem_34 ((artinGaloisDef_132 x.1 + artinGaloisDef_132 y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * matrixLinearDef_20 Ω (P x)) * e2

omit [DecidableEq n] in
theorem has_deriv_deriv_eq_of_diff_lem_16 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem MatrixLinearNs1282.complex_analytic_eq_zero_of_deriv_lem (h : MatrixLinearNs1282 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (abelianHeightsDef_556 2 Ω) z t = c • abelianHeightsDef_556 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have matrix_linear_eq_lem_6810 := analytic_eq_lem_26 h
  have prop_fld_2294 : Differentiable ℂ (matrixLinearDef_20 Ω) := differentiableOn_univ.1 matrix_linear_eq_lem_6810.differentiableOn
  have val_iff_lem_160 : Differentiable ℂ (abelianHeightsDef_556 2 Ω) := differentiableOn_univ.1
    (analytic_eq_of_diff_on_diff_lem_10 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (matrixLinearDef_20 Ω) w t
  have core_arithmetic_lt_lem_528 : Differentiable ℂ D :=
    (differentiableOn_univ.1 matrix_linear_eq_lem_6810.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have core_arithmetic_exists_lem_50 : matrixLinearDef_20 Ω ≠ 0 := fun e => h.complex_analytic_ne_zero_lem_26 (funext fun a => by simp [CoreArithmeticNs1748, e])
  have hd := abs_ne_zero_of_diff_lem prop_fld_2294 core_arithmetic_exists_lem_50
  have ho : IsOpen {w | matrixLinearDef_20 Ω w ≠ 0} := isOpen_ne_fun prop_fld_2294.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := complex_analytic_exists_lem_106 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / matrixLinearDef_20 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := sum_eq_lem_1658 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((has_deriv_deriv_eq_of_diff_lem_16 prop_fld_2294 z (x - z) t).fun_mul (has_deriv_deriv_eq_of_diff_lem_16 prop_fld_2294 z (y - z) t)).fun_mul
      (has_deriv_deriv_eq_of_diff_lem_16 prop_fld_2294 z (u - z) t)).fun_mul (has_deriv_deriv_eq_of_diff_lem_16 prop_fld_2294 z (w - z) t)
    have sqrtNormIntegralDef := has_deriv_deriv_eq_of_diff_lem_16 val_iff_lem_160 z 0 t
    simp only [add_zero, k] at sqrtNormIntegralDef
    have core_arithmetic_le_lem_1308 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 sqrtNormIntegralDef i).const_mul (e i)
    simp only [he] at core_arithmetic_le_lem_1308
    have core_arithmetic_le_lem_2090 := l1.unique core_arithmetic_le_lem_1308
    have core_arithmetic_le_lem_6338 : ∑ i, e i * (c • abelianHeightsDef_556 2 Ω z) i = c * ∑ i, e i * abelianHeightsDef_556 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [core_arithmetic_le_lem_6338, he] at core_arithmetic_le_lem_2090
    simp only [zero_smul, add_zero, add_sub_cancel] at core_arithmetic_le_lem_2090
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : matrixLinearDef_20 Ω x ≠ 0 := hx
    have hy' : matrixLinearDef_20 Ω y ≠ 0 := hy
    have hu' : matrixLinearDef_20 Ω u ≠ 0 := hu
    have hw' : matrixLinearDef_20 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination core_arithmetic_le_lem_2090)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have CombinatoricsGraphNs734 : ∀ w, matrixLinearDef_20 Ω w ≠ 0 → N w = D w / matrixLinearDef_20 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (matrixLinearDef_20 Ω w)⁻¹ - C.toAdd) w :=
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
  have ArtinGaloisNs2240 : ∀ l, N (convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) = Real.pi * I * (-2 * (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := complex_analytic_ne_zero_lem_66 h l
    have l1 := has_deriv_deriv_eq_of_diff_lem_16 prop_fld_2294 w (convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) t
    have sqrtNormIntegralDef := has_deriv_deriv_eq_of_diff_lem_16 prop_fld_2294 w 0 t
    simp only [add_zero] at sqrtNormIntegralDef
    have core_arithmetic_le_lem_1308 : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ t)).const_add
        (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have core_arithmetic_le_lem_2090 := (core_arithmetic_le_lem_1308.cexp.const_mul κ).fun_mul sqrtNormIntegralDef
    simp only [hκ, ex] at l1
    have core_arithmetic_le_lem_6338 := l1.unique core_arithmetic_le_lem_2090
    simp only [zero_smul, add_zero] at core_arithmetic_le_lem_6338
    have hw' : matrixLinearDef_20 Ω w ≠ 0 := hw
    have core_arithmetic_exists_lem_718 : matrixLinearDef_20 Ω (w + convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_520 (complex_analytic_ne_zero_lem_34 _)) hw'
    have e1 := CombinatoricsGraphNs734 _ core_arithmetic_exists_lem_718
    rw [map_add, CombinatoricsGraphNs734 _ hw', hκ] at e1
    simp only [D, core_arithmetic_le_lem_6338, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_eq_hyp_7516 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := ArtinGaloisNs2240 (0, Pi.single i 1)
    have e : convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [complex_analytic_eq_zero_lem_50]
      funext j
      by_cases e : j = i
      · subst e; simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct]
      · simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, e]
    rw [e, val_fld_682, complex_analytic_eq_zero_lem_50] at this
    simpa [artinGaloisDef_132, dotProduct] using this
  funext i
  have := ArtinGaloisNs2240 (Pi.single i 1, 0)
  rw [val_fld_682, h_eq_hyp_7516, complex_analytic_eq_lem_60] at this
  have e : artinGaloisDef_132 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : artinGaloisDef_132 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [artinGaloisDef_132]
      · simp [artinGaloisDef_132, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end CoreArithmeticNs1168.K
