import Proofs.ComplexAnalytic.QComplexAnalyticNs90
import Proofs.PolynomialRings.PAbsEqZero
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.CoreArithmetic.LDerivEqCont

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.Q
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H PureShimura.ArtinGaloisNs2080.P
open PureShimura.L (matrix_linear_eq_lem_10916 submodule_eq_lem_448)
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem)
variable {D : PolynomialRingsNs280} {g g' : CoreArithmeticNs1920 D.n ℝ}

theorem matrix_eq_lem_2484 (g g' : CoreArithmeticNs1920 D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_1016 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← matrix_eq_lem_2484, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem det_eq_lem_216 (h : CoreArithmeticNs1730 D g) (h' : CoreArithmeticNs1730 D g') : CoreArithmeticNs1730 D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.MatrixLinearNs2814.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem matrix_linear_eq_lem_9674 (a : N.MatrixLinearNs34 D g) (x y : IsPolynomialRingsEqPred490 D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (matrix_det_eq_lem_186 a).1
  have p := matrix_eq_lem_1880 a
  have c := L.matrix_linear_eq_of_matrix_lem_1158 g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, e, c, mulVec_mulVec (mvpoly_poly_eq_lem_10 x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem complex_analytic_eq_zero_lem_66 (x : IsPolynomialRingsEqPred490 D.n ℝ) : D.co x x = 0 := by
  have : D.artinGaloisDef_152 x *ᵥ mvpoly_poly_eq_lem_10 x = 0 := L.matrix_linear_eq_zero_lem_986 _
  rw [PolynomialRingsNs280.co, show D.pm x *ᵥ mvpoly_poly_eq_lem_10 x = 0 by
    rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem complex_analytic_eq_lem_418 (cn : IsDiffAbsExistsPred) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) : IsMatrixDetIffPred := by
  intro D c y hy
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', CoreArithmeticNs1730 D h ∧ CoreArithmeticNs1730 D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (matrix_linear_eq_lem_10916 _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.det_mem_lem_16 D Y, ((cn D).2.1 _ (L.det_mem_lem_16 D Y)).1, mul_nonsing_inv _ (L.det_mem_lem_16 D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := matrix_linear_exists_lem c matrix_linear_eq_lem_10916 submodule_eq_lem_448 mvpoly_poly_coeff_le_lem_62
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ mvpoly_poly_coeff_le_lem_62
  rw [c.op.2.2.2.1 (z.trans ((complex_analytic_eq_zero_lem_66 _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have matrix_linear_eq_lem_6810 : ∀ f : CoreArithmeticNs3660 D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (artin_galois_prop_lem_1672 _).1 (core_arithmetic_mem_lem_486 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : CoreArithmeticNs3660 D →ₐ[ℂ] ComplexAnalyticNs90 c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, matrix_linear_eq_lem_6810 f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : CoreArithmeticNs3660 D, E.1 = D.detDef_26 (h'.map ofReal) := ⟨⟨_, det_norm_ne_zero_lem cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.detDef_26 (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (IsAbsPropPred42 cn a m).2, matrix_eq_lem_1016 u', core_arithmetic_eq_lem_21562 cn m]
  obtain ⟨A, _, _, R, π, matrixLinearDef_510, lo, eq, r, sub⟩ := mvpoly_poly_eventually_lem_40 c.N
  have tensorPower : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have wittWittMvpolyDef_10 : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, matrixLinearDef_510, lo, ?_, ?_,
    (wittWittMvpolyDef_10 E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ mvpoly_poly_coeff_le_lem_62)), fun f => ⟨wittWittMvpolyDef_10 f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, matrix_eq_lem_1016 u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, matrix_eq_lem_1880 a.1, mul_assoc, matrix_eq_lem_1016 u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (matrix_linear_eq_lem_6810 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [tensorPower]
    rw [show (R.matrix_linear_ne_zero_lem_760 fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => mvpoly_poly_det_exists_lem_2 p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := polynomial_rings_eq_lem_3836 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 a m.1 (core_arithmetic_mem_lem_486 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 a (E ^ k).2).1 fun i => (f i).2.1
    have s' : deriv_dvd_lem c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => mvpoly_poly_det_exists_lem_2 p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.detDef_26 _ _), e1 _ m.1, mul_one]
  · have b := det_eq_lem_216 (det_eq_lem_216 a' (mvpoly_poly_tot_deg_exists_lem_18 i)) a
    have hg : ∀ x, h *ᵥ (h' * submoduleMatrixMatrixDef_2 g * h) *ᵥ x = matrix_linear_eq_lem_120 D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have linear_recurrence_eq_lem_96 : (h' * submoduleMatrixMatrixDef_2 g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show submoduleMatrixMatrixDef_2 g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have mvpolyPolyDef_950 : ∀ x ∈ D.X, D.detDef_26 ((h' * submoduleMatrixMatrixDef_2 g * h).map ofReal) x =
        E.1 (matrix_linear_eq_lem_120 D g (h *ᵥ x)) * D.detDef_26 (coeff_deg_sum_mem_lem g) (h *ᵥ x) * D.detDef_26 (h.map ofReal) x := fun x m => by
      rw [matrix_eq_lem_2484, matrix_eq_lem_2484, (IsAbsPropPred42 cn a m).2, (IsAbsPropPred42 cn (mvpoly_poly_tot_deg_exists_lem_18 i) (a.2 x m)).2, hE, matrix_mem_lem_68]; rfl
    rw [show G * h'.map ofReal * coeff_deg_sum_mem_lem g * (h.map ofReal * c.B) = G * ((h' * submoduleMatrixMatrixDef_2 g * h).map ofReal * c.B) by
      simp only [matrix_eq_lem_2484, matrix_mem_lem_68, Matrix.mul_assoc]]
    generalize h' * submoduleMatrixMatrixDef_2 g * h = s at b hg linear_recurrence_eq_lem_96 mvpolyPolyDef_950
    have mvpolyPolyDef_504 : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := matrix_eq_lem_1880 b.1 D.y₀
      rw [linear_recurrence_eq_lem_96] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at mvpolyPolyDef_504
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' coreArithmeticDef_570 => ?_⟩
    rw [tensorPower, tensorPower, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := c.bij.2 _ (b.2 _ m.1)
    have matrix_linear_ne_zero_lem_334 := matrix_linear_eq_lem_9674 b.1 D.y₀ (c.pt v)
    rw [linear_recurrence_eq_lem_96, ← core_arithmetic_exists_lem_182, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← mvpolyPolyDef_504, ← mulVec_mulVec] at matrix_linear_ne_zero_lem_334
    have core_arithmetic_eq_lem_9840 := matrix_linear_eq_lem_128 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 b m.1 (A := T) (by
      rw [Matrix.mul_assoc, mvpolyPolyDef_504, ← Matrix.mul_assoc, ← matrix_eq_lem_1880 b.1, Matrix.mul_assoc])
    rw [mvpolyPolyDef_950 _ m.1] at core_arithmetic_eq_lem_9840
    rw [← c.op.2.2.2.1 matrix_linear_ne_zero_lem_334, witt_subspace_eq_lem_336, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (matrix_linear_eq_lem_120 D g (h *ᵥ c.pt v)) ^ k * f.1 (matrix_linear_eq_lem_120 D g (h *ᵥ c.pt v)))
    rw [coreArithmeticDef_570, ArtinGaloisNs2080.cont_measurable_norm_eq_lem, mul_div_assoc', div_eq_iff (pow_ne_zero _ (matrixLinearDef_888 cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (matrix_linear_eq_lem_120 D g (h *ᵥ c.pt v)) * D.detDef_26 (coeff_deg_sum_mem_lem g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (matrix_linear_eq_lem_120 D g (h *ᵥ c.pt v)) * D.detDef_26 (coeff_deg_sum_mem_lem g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * core_arithmetic_eq_lem_9840]
    ring

end PureShimura.ArtinGaloisNs2080.Q
