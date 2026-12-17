import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetSubmodule45
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.Ab
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} (c : AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {y : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℝ} {v : Fin c.N → ℂ}

theorem aux_eq_lem_4174 (h : y ∈ D.X) (x : aux_sym_3583 D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := aux_sym_298.aux_sym_9507.eq_of_complex_lem_754 (aux_sym_298.aux_sym_9507.eq_of_complex_lem_819 (aux_sym_283 h) x)
theorem aux_eq_lem_7295 (a : N.AuxNs120 D g) (y : aux_sym_3583 D.n ℝ) : g.map ofReal * D.aux_sym_905 y = D.aux_sym_905 (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, L.complex_eq_lem_106, L.complex_eq_lem_106]
  exact this
theorem aux_lem_19037 (a : N.AuxNs120 D g) : N.AuxNs120 D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 x, mulVec_add, mulVec_smul, ← L.eq_of_matrix_lem_759, ← L.eq_of_matrix_lem_759, aux_eq_lem_15803, aux_eq_lem_15803, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (aux_eq_lem_7295 a _) (aux_eq_lem_7295 a _)⟩
theorem aux_eq_lem_10161 (a : N.AuxNs120 D g) (y : aux_sym_3583 D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [AuxStruct54.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, aux_eq_lem_7295 a, (SemiconjBy.pow_right (aux_eq_lem_7295 a y) 2).eq]
theorem aux_eq_lem_145 (R : Type) [Field R] [CharZero R] {α : aux_sym_5046 D.n ℚ} {γ δ : aux_sym_5527 D.n} (e : aux_sym_5088 δ * α = α * aux_sym_5088 γ) :
    aux_sym_7426 R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * aux_sym_7426 R γ := by
  have k : ∀ γ : aux_sym_5527 D.n, (Rat.castHom R).mapMatrix (aux_sym_5088 γ) = aux_sym_7426 R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem aux_sym_53 (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((aux_sym_298.aux_sym_9507.trans hc ce aux_sym_4150 h (aux_sym_298.MatrixDetNs28.aux_sym_1307 c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, aux_eq_lem_4174 h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (aux_sym_298.aux_sym_9507.aux_sym_8781 hc ce aux_sym_4150 h).isUnit) x
    obtain ⟨w, a⟩ := aux_sym_298.MatrixDetNs28.aux_decl_369 c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, aux_eq_lem_4174 h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ aux_sym_135 (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (aux_sym_5271 (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change aux_sym_298.MatrixDetNs28.aux_decl_12 D _ _ = aux_sym_298.MatrixDetNs28.aux_decl_12 D _ _
  rw [map_smul, aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, aux_sym_298.MatrixDetNs28.aux_sym_352 c hc ce h (aux_sym_298.aux_sym_9507.eq_of_complex_lem_411 (aux_sym_283 (c.bij.1 v h).1) u), smul_eq_mul]

theorem aux_sym_1508 (a : aux_sym_4497 D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (F.restrictScalars ℝ) _).comp
      (aux_sym_298.MvpolyMatrixNs34.analytic_lem hc ce aux_sym_4150 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, aux_sym_1112, L.eq_of_matrix_lem_759, mulVec_mulVec, ← aux_eq_lem_10161 a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem aux_sym_3635 (a : aux_sym_4497 D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := aux_sym_53 c hc ce (a.2 _ (c.bij.1 v h).1)
  (aux_sym_1508 c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem aux_mem_lem_987 (h : aux_sym_4497 D g) {f : aux_sym_3583 D.n ℝ → ℂ} (m : f ∈ D.aux_sym_4913) : (fun y => f (g *ᵥ y)) ∈ D.aux_sym_4913 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (aux_sym_6589 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v aux_sym_6589).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(aux_sym_8271 c).2 ((((aux_sym_8271 c).1 a).comp (aux_sym_3635 c hc ce h) fun v aux_sym_6589 => (mm v aux_sym_6589).1).congr
    fun v aux_sym_6589 => congrArg f (mm v aux_sym_6589).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem aux_sym_120 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) (cm : auxDef_4475) : SL := fun D α h => by
  have a : aux_sym_4497 D (aux_sym_4062 α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.matrix_subset_lem h).1.1),
    L.aux_eq_lem_6556 h.2.2⟩, h.2.2.2⟩
  have q : (aux_sym_4062 α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := aux_lem_19037 a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := aux_sym_1771 D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨aux_sym_9876 (aux_mem_lem_987 c hc ce a ((aux_sym_10006 D).mul_mem m.1 ((aux_sym_10006 D).pow_mem
      (mem_of_complex_lem_2 cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, aux_eq_lem_13875 cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (aux_sym_364 D δ)
      have e2 : aux_sym_4062 α *ᵥ aux_sym_47 γ y = aux_sym_47 δ (aux_sym_4062 α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (aux_eq_lem_145 ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show aux_sym_364 D δ * _ = _ * aux_sym_364 D γ from aux_eq_lem_145 ℂ e, (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← aux_sym_364, ← aux_sym_364, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := aux_sym_5355 D c
    exact (m fun y => c.cd (aux_sym_4062 α *ᵥ y) p).1 ((aux_sym_8271 c).2 (differentiableOn_pi.1 (aux_sym_3635 c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := aux_sym_53 c hc ce hy
    rw [(aux_sym_1508 c hc ce a m1 (G := G) (by rw [aux_sym_1112, e, g1])).fderiv, aux_sym_1112, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end aux_sym_6671.aux_sym_2902.Ab
