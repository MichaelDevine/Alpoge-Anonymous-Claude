import Proofs.Derivation.DerivationMatrixLinearMap
import Proofs.MvPolynomial.MvpolyMatrixDetEq78
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.Q
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.L (aux_lem_25823 aux_lem_31058)
open aux_sym_6671.aux_sym_2902 (aux_decl_357)
variable {D : AuxStruct54} {g g' : aux_sym_5046 D.n ℝ}

theorem aux_eq_lem_13605 (g g' : aux_sym_5046 D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_5421 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← aux_eq_lem_13605, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem aux_sym_6450 (h : aux_sym_4497 D g) (h' : aux_sym_4497 D g') : aux_sym_4497 D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.aux_sym_10576.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem aux_eq_lem_11382 (a : N.AuxNs120 D g) (x y : aux_sym_3583 D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (aux_lem_19037 a).1
  have p := aux_eq_lem_10161 a
  have c := L.eq_of_matrix_lem_759 g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [AuxStruct54.co, AuxStruct54.co, e, c, mulVec_mulVec (aux_sym_135 x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem aux_eq_zero_lem_1764 (x : aux_sym_3583 D.n ℝ) : D.co x x = 0 := by
  have : D.aux_sym_905 x *ᵥ aux_sym_135 x = 0 := L.aux_sym_6513 _
  rw [AuxStruct54.co, show D.pm x *ᵥ aux_sym_135 x = 0 by
    rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem aux_lem_13759 (cn : auxDef_10560) (aux_sym_5355 : aux_sym_298.auxDef_229) : matrixDetAlgHomDef := by
  intro D c y hy
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', aux_sym_4497 D h ∧ aux_sym_4497 D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (aux_lem_25823 _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.exp_mem_lem_10 D Y, ((cn D).2.1 _ (L.exp_mem_lem_10 D Y)).1, mul_nonsing_inv _ (L.exp_mem_lem_10 D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := aux_sym_53 c aux_lem_25823 aux_lem_31058 aux_sym_4150
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ aux_sym_4150
  rw [c.op.2.2.2.1 (z.trans ((aux_eq_zero_lem_1764 _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have aux_sym_5420 : ∀ f : aux_sym_10006 D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (aux_sym_5811 _).1 (aux_mem_lem_987 c aux_lem_25823 aux_lem_31058 a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : aux_sym_10006 D →ₐ[ℂ] AuxNs3480 c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, aux_sym_5420 f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : aux_sym_10006 D, E.1 = D.aux_sym_9256 (h'.map ofReal) := ⟨⟨_, mem_of_complex_lem_2 cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.aux_sym_9256 (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (aux_sym_7843 cn a m).2, aux_eq_lem_5421 u', aux_eq_lem_13875 cn m]
  obtain ⟨A, _, _, R, π, aux_sym_3558, lo, eq, r, sub⟩ := aux_sym_7778 c.N
  have aux_sym_9569 : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have aux_sym_8264 : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, aux_sym_3558, lo, ?_, ?_,
    (aux_sym_8264 E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ aux_sym_4150)), fun f => ⟨aux_sym_8264 f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, aux_eq_lem_5421 u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, aux_eq_lem_10161 a.1, mul_assoc, aux_eq_lem_5421 u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (aux_sym_5420 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [aux_sym_9569]
    rw [show (R.aux_sym_9735 fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => aux_sym_4684 p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := aux_eq_lem_8597 c aux_lem_25823 aux_lem_31058 a m.1 (aux_mem_lem_987 c aux_lem_25823 aux_lem_31058 a (E ^ k).2).1 fun i => (f i).2.1
    have s' : aux_decl_357 c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => aux_sym_4684 p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.aux_sym_9256 _ _), e1 _ m.1, mul_one]
  · have b := aux_sym_6450 (aux_sym_6450 a' (aux_sym_5026 i)) a
    have hg : ∀ x, h *ᵥ (h' * aux_sym_4062 g * h) *ᵥ x = aux_sym_192 D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have aux_sym_1305 : (h' * aux_sym_4062 g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show aux_sym_4062 g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have aux_sym_7167 : ∀ x ∈ D.X, D.aux_sym_9256 ((h' * aux_sym_4062 g * h).map ofReal) x =
        E.1 (aux_sym_192 D g (h *ᵥ x)) * D.aux_sym_9256 (aux_decl_38 g) (h *ᵥ x) * D.aux_sym_9256 (h.map ofReal) x := fun x m => by
      rw [aux_eq_lem_13605, aux_eq_lem_13605, (aux_sym_7843 cn a m).2, (aux_sym_7843 cn (aux_sym_5026 i) (a.2 x m)).2, hE, aux_eq_lem_4380]; rfl
    rw [show G * h'.map ofReal * aux_decl_38 g * (h.map ofReal * c.B) = G * ((h' * aux_sym_4062 g * h).map ofReal * c.B) by
      simp only [aux_eq_lem_13605, aux_eq_lem_4380, Matrix.mul_assoc]]
    generalize h' * aux_sym_4062 g * h = s at b hg aux_sym_1305 aux_sym_7167
    have aux_sym_3823 : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := aux_eq_lem_10161 b.1 D.y₀
      rw [aux_sym_1305] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at aux_sym_3823
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' aux_sym_2110 => ?_⟩
    rw [aux_sym_9569, aux_sym_9569, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := c.bij.2 _ (b.2 _ m.1)
    have aux_sym_4257 := aux_eq_lem_11382 b.1 D.y₀ (c.pt v)
    rw [aux_sym_1305, ← aux_sym_1492, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← aux_sym_3823, ← mulVec_mulVec] at aux_sym_4257
    have aux_sym_4350 := aux_sym_211 c aux_lem_25823 aux_lem_31058 b m.1 (A := T) (by
      rw [Matrix.mul_assoc, aux_sym_3823, ← Matrix.mul_assoc, ← aux_eq_lem_10161 b.1, Matrix.mul_assoc])
    rw [aux_sym_7167 _ m.1] at aux_sym_4350
    rw [← c.op.2.2.2.1 aux_sym_4257, aux_sym_1323, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (aux_sym_192 D g (h *ᵥ c.pt v)) ^ k * f.1 (aux_sym_192 D g (h *ᵥ c.pt v)))
    rw [aux_sym_2110, aux_sym_7103.aux_sym_273, mul_div_assoc', div_eq_iff (pow_ne_zero _ (aux_sym_6258 cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (aux_sym_192 D g (h *ᵥ c.pt v)) * D.aux_sym_9256 (aux_decl_38 g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (aux_sym_192 D g (h *ᵥ c.pt v)) * D.aux_sym_9256 (aux_decl_38 g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * aux_sym_4350]
    ring

end aux_sym_6671.aux_sym_7103.Q
