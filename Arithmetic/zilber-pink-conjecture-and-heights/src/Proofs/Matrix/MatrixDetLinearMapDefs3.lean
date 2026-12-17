import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.Convex.ConvexPolyRingHom
import Proofs.MvPolynomial.MvpolyPolyMatrixEq72
import Proofs.Polynomial.PolyMatrixDetEq65
import Proofs.Matrix.MatrixSubmoduleLinIndep19
import Proofs.Norm.ComplexNorm

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_9386
open aux_sym_6671 Matrix Complex Metric Filter Topology Function.Periodic
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 aux_decl_331 aux_sym_7848 complex_eq_lem_401 aux_eq_lem_3120)
open aux_sym_6671.aux_sym_10665.P (aux_sym_8306 aux_decl_406 E aux_sym_4150 aux_eq_lem_9013 aux_sym_5116)
open scoped Real
structure aux_sym_10496 : Prop where
  (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (ev : N.submoduleContinuousExpDef) (aux_sym_1771 : aux_sym_298.auxDef_11976)
variable {D : AuxStruct54} {x y y' e : aux_sym_3583 D.n ℝ} {A g : aux_sym_5046 D.n ℂ}

def aux_sym_5458 (A : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ D.aux_sym_68 y * A = A ∧ ∃ u, A * u = D.aux_sym_68 y
theorem aux_sym_5458.aux_sym_79 (h : aux_sym_5458 A x) (a : AuxNs120 D g) (t : complexDef_122 D g x y) : aux_sym_5458 (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := aux_sym_10665.P.aux_sym_192 hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, aux_sym_5116 m.a], u * (g⁻¹ * D.aux_sym_68 y), ?_⟩
  rw [mul_assoc, aux_sym_5116 k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem aux_sym_5458.to (h : aux_sym_5458 A x) (a : AuxNs120 D g) (h' : aux_sym_5458 (g * A) y) : complexDef_122 D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (aux_sym_135 x)).symm
  have q : aux_decl_331 (ad D.L ℂ (g *ᵥ aux_sym_135 x)) * g = g * D.aux_sym_68 x := by
    simp only [aux_decl_331, AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_905, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, aux_sym_5116 s]
  have t : ∀ {a b}, aux_decl_331 (ad D.L ℂ b) * aux_decl_331 (ad D.L ℂ a) = aux_decl_331 (ad D.L ℂ a) → aux_sym_7848 (ad D.L ℂ a) * aux_sym_7848 (ad D.L ℂ b) = aux_sym_7848 (ad D.L ℂ a) :=
    fun h => transpose_injective (aux_eq_lem_3120 (L.det_ne_zero_lem_7 D.mem) (by rw [transpose_mul, mul_assoc, complex_eq_lem_401, ← mul_assoc, complex_eq_lem_401, mul_assoc, h]))
  refine ⟨hy, N.MatrixDetNs5.aux_eq_lem_16417 (N.MatrixDetNs5.aux_sym_4638 (N.MatrixDetNs5.aux_sym_8728 hy) (t (aux_eq_lem_3120 a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact aux_sym_5116 h' u
  · show _ * D.aux_sym_68 y = D.aux_sym_68 y
    rw [← k', mul_assoc g, aux_sym_5116 q, mul_assoc, aux_sym_5116 h]
theorem aux_sym_5458.mul (h : aux_sym_5458 A y) (d : g.det ≠ 0) : aux_sym_5458 (A * g) y :=
  ⟨h.1, aux_sym_5116 h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem aux_sym_5458.smul (h : aux_sym_5458 A y) {t : ℂ} (n : t ≠ 0) : aux_sym_5458 (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem of_complex_tendsto_lem_5 {l : Filter ℂ} [l.NeBot] {a b : ℂ → aux_sym_3583 D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, complexDef_122 D g (a s) (b s)) : complexDef_122 D g x y := by
  have c : Continuous (aux_sym_135 : aux_sym_3583 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.aux_sym_68 := by unfold AuxStruct54.aux_sym_68 AuxStruct54.aux_sym_905 ad aux_sym_135; fun_prop
  have aux_sym_10146 : Continuous fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => aux_sym_135 p.2 - g *ᵥ aux_sym_135 p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have aux_sym_10046 : Continuous fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => D.aux_sym_68 p.2 := c2.comp continuous_snd
  have := (isClosed_eq (aux_sym_10046.matrix_mulVec aux_sym_10146) aux_sym_10146).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def aux_sym_9571 (A : aux_sym_5046 D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (aux_decl_406 (D.aux_sym_68 D.y₀) A).det fun q => (A * (aux_decl_406 (D.aux_sym_68 D.y₀) A).adjugate) q.1 q.2
theorem mem_of_subalgebra_complex_lem_4 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → aux_sym_5046 D.n ℂ} (h : aux_sym_5904 𝓡 A) (o) : (fun s => aux_sym_9571 (A s) o) ∈ 𝓡 := by
  have k : aux_sym_5904 𝓡 fun s => aux_decl_406 (D.aux_sym_68 D.y₀) (A s) := (((aux_sym_5904.const _).mul h).mul (aux_sym_5904.const _)).add (aux_sym_5904.const _)
  let B : aux_sym_5046 D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem eq_of_complex_lem_167 {Z Z' : aux_sym_3583 D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.aux_sym_7377 (L.aux_sym_5935 _ _)).trans (L.aux_eq_lem_7702 c t t')
theorem aux_sym_7247 : D.e2 0 = 1 := by rw [AuxStruct54.e2, L.aux_eq_zero_lem_1359]; simp
theorem aux_sym_10146 (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (aux_sym_135 e) * ad D.L ℂ (aux_sym_135 e) * ad D.L ℂ (aux_sym_135 e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.complex_eq_lem_106 e).symm] at this
theorem aux_sym_6991 (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • aux_sym_135 e) = D.e2 (w • aux_sym_135 e) * D.e2 (z • aux_sym_135 e) := by
  rw [add_smul, eq_of_complex_lem_167] <;> simp only [L.aux_sym_8511, smul_mul_smul_comm, aux_sym_10146 h, smul_zero, mul_comm w z]

variable (H : aux_sym_10496)
include H
theorem aux_sym_5458.eq (h : aux_sym_5458 A y) (h' : aux_sym_5458 A y') : y' = y := (((H.aux_sym_1524 D).2.2 y h.1).2.2.2 1 y N.MatrixDetNs5.aux_lem_2885 (N.MatrixDetNs5.aux_lem_778 h.1)).1 _
  (h.to N.MatrixDetNs5.aux_lem_2885 ((one_mul A).symm ▸ h'))
theorem aux_lem_8429 (h : y ∈ D.X) : aux_sym_5458 (E D y * D.aux_sym_68 D.y₀) y :=
  aux_sym_5458.aux_sym_79 ⟨aux_sym_4150, aux_eq_lem_9013 aux_sym_4150, 1, mul_one _⟩ (aux_sym_10665.P.aux_sym_7565 H.ch H.aux_sym_1524 h).1 (aux_sym_10665.P.aux_sym_7565 H.ch H.aux_sym_1524 h).2.1
theorem aux_lem_29 (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : complexDef_122 D (D.e2 (aux_sym_135 e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ aux_sym_2962.AuxNs2466.aux_lem_2154 ((L.exp_mem_lem_10 D e).2 x m)
theorem of_complex_lem_683 (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : AuxNs120 D (D.e2 (w • aux_sym_135 e)) :=
  (H.aux_sym_1524 D).1 _ (by rw [L.aux_sym_8511, smul_pow, pow_three' (ad _ _ _), aux_sym_10146 h, smul_zero])
theorem aux_sym_81 (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, complexDef_122 D (D.e2 (w • aux_sym_135 e)) x y :=
  ⟨_, (show aux_sym_135 (w.re • e) = w • aux_sym_135 e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    aux_lem_29 H (by rw [L.aux_sym_8511, smul_pow, h, smul_zero]) m⟩
theorem aux_sym_94 (D : AuxStruct54) : ∃ (n : ℕ) (K : aux_sym_9049 n (Fin D.n × Fin D.n)) (pt : _ → aux_sym_3583 D.n ℝ) (B : _ →L[ℂ] aux_sym_3583 D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (AuxStruct77 K (aux_sym_9571 A) → aux_sym_5458 A (pt (K.Λ (aux_sym_225 (aux_sym_9571 A))))) ∧ ∀ y, A * D.aux_sym_68 D.y₀ = A → aux_sym_5458 A y → AuxStruct77 K (aux_sym_9571 A) := by
  obtain ⟨c, -⟩ := H.aux_sym_1771 D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.aux_sym_68 D.y₀) ∘ₗ L.aux_sym_5248 D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((aux_sym_779.inj aux_sym_4150 (pm v) fun u w => by
      rw [← aux_sym_779.aux_eq_lem_10497 w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.aux_sym_68 D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : aux_sym_9049 c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.aux_sym_68 D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.aux_sym_68 D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.MatrixDetNs5.complex_analytic_iff_lem_4.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (aux_sym_5904.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (aux_sym_779.complex_eq_lem_584 (aux_sym_779.aux_lem_4386 aux_sym_4150 (pm v)) (aux_sym_8411.of_complex_lem_594 aux_sym_4150 u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.aux_sym_5420.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (aux_decl_406 (D.aux_sym_68 D.y₀) A).det ≠ 0 := n
    have := (aux_lem_8429 H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (aux_decl_406 (D.aux_sym_68 D.y₀) A).det⁻¹ • (A * adjugate (aux_decl_406 _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.aux_sym_5420.2 v, k] at this
  have p := aux_eq_lem_9013 (D := D) aux_sym_4150
  have d : (aux_decl_406 (D.aux_sym_68 D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((aux_sym_10665.P.aux_lem_31598 p A (u * E D y)).symm.trans (aux_sym_10665.P.aux_eq_lem_16056 (by
    rw [a, aux_sym_5116 k, mul_assoc, mul_assoc, (aux_sym_10665.P.aux_lem_6142 H.ch H.aux_sym_1524 m).a, aux_sym_5116 (aux_sym_10665.P.aux_sym_7565 H.ch H.aux_sym_1524 m).2.2, p])))).ne_zero
  have e1 : E D y * D.aux_sym_68 D.y₀ * aux_decl_406 (D.aux_sym_68 D.y₀) A = A := by
    rw [aux_decl_406, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, aux_sym_5116 p, show D.aux_sym_68 D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, aux_sym_5116 (aux_sym_10665.P.aux_sym_9366 H.ch H.aux_sym_1524 m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (aux_sym_10665.P.aux_sym_7565 H.ch H.aux_sym_1524 m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.aux_sym_68 D.y₀ =
    (aux_decl_406 (D.aux_sym_68 D.y₀) A).det⁻¹ • (A * adjugate (aux_decl_406 (D.aux_sym_68 D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem aux_sym_233 : auxDef_2938 := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact aux_sym_81 H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := aux_sym_94 H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, AuxStruct77 K (aux_sym_9571 (D.e2 (w • aux_sym_135 e) * (D.e2 (B v) * D.aux_sym_68 D.y₀))) ↔ ∃ y, complexDef_122 D (D.e2 (w • aux_sym_135 e)) (pt v) y := fun v u w =>
    have s : aux_sym_5458 (D.e2 (B v) * D.aux_sym_68 D.y₀) (pt v) := (d1 v u).2.1 ▸ aux_lem_8429 H (d1 v u).1
    ⟨fun a => ⟨_, s.to (of_complex_lem_683 H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, aux_eq_lem_9013 aux_sym_4150]) (s.aux_sym_79 (of_complex_lem_683 H h w) t)⟩
  have := aux_lem_12857 (f := fun q => aux_sym_9571 (D.e2 ((q.2 - I) • aux_sym_135 e) * (D.e2 (B q.1) * D.aux_sym_68 D.y₀))) (mem_of_subalgebra_complex_lem_4 ((aux_sym_9621.e2 fun i => mul_mem
    (sub_mem aux_mem_lem_2081 ((aux_sym_2937 _).algebraMap_mem I)) ((aux_sym_2937 _).algebraMap_mem _)).mul ((aux_sym_9621.e2 fun i => mem_of_complex_lem_164 fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (aux_sym_5904.const _)))) (fun v u τ t => (k v u _).2 (aux_sym_81 H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem complex_mem_of_deriv_norm_lem (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → aux_sym_5046 D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ aux_sym_4628, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.aux_sym_68 D.y₀ = m z ∧ ∃ y, aux_sym_5458 (D.e2 (z • aux_sym_135 e) * m z) y)
    (aux_sym_8744 : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : AuxNs11 e ∧ ∃ β : ℂ → aux_sym_3583 D.n ℝ, Set.MapsTo β aux_sym_9057 D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) aux_sym_9057 ∧ ∀ z ∈ aux_sym_4628, aux_sym_5458 (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := aux_sym_94 H D
  choose M aux_sym_2996 aux_sym_8077 using fun i j => aux_sym_554 (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact aux_sym_8744 z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ aux_sym_2937 aux_sym_9057) ∧ ∀ z ∈ aux_sym_4628, ∀ w, f (qParam 1 z, w) = aux_sym_9571 (qParam 1 z ^ k • (D.e2 (w • aux_sym_135 e) * m z)) :=
    ⟨fun q => aux_sym_9571 (D.e2 (q.2 • aux_sym_135 e) * of fun i j => M i j q.1), mem_of_subalgebra_complex_lem_4 ((aux_sym_9621.e2 fun i => mul_mem aux_mem_lem_2081 ((aux_sym_2937 _).algebraMap_mem _)).mul
      fun i j => mem_of_complex_lem_164 (aux_sym_2996 i j)), fun z u w => congrArg aux_sym_9571 ((congrArg (D.e2 (w • aux_sym_135 e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => aux_sym_8077 i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ aux_sym_4628, ∀ w, (∀ x ∈ D.X, ∃ y, complexDef_122 D (D.e2 ((w - z) • aux_sym_135 e)) x y) → AuxStruct77 K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.aux_sym_79 (of_complex_lem_683 H h _) t).smul (q0 z)
    rw [← mul_assoc, ← aux_sym_6991 h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, aux_sym_5369, aux_sym_4354⟩ := aux_sym_10440 f1 fun z u w i => g1 z u w fun x => aux_sym_81 H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ aux_sym_4628, ∀ w, AuxStruct77 K (F (qParam 1 z, w)) → aux_sym_5458 (D.e2 (w • aux_sym_135 e) * m z) (pt (K.Λ (aux_sym_225 (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, aux_sym_4369⟩ := (aux_sym_5369 _ (aux_lem_15541.2 u) w).2 (exp_ne_zero _)
    rw [aux_sym_4369, f2 z u] at s ⊢
    have := ((d3 _).1 ((iff_of_complex_lem_4 t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← aux_eq_lem_9953 t0] at this
  have aux_sym_8244 : ∀ w, ∀ x ∈ aux_sym_9057, AuxStruct77 K (F (x, w)) → K.Λ (aux_sym_225 (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (aux_sym_225 (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.aux_sym_5420.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => aux_sym_225 (F (x, w)))
      (complex_analytic_of_norm_lem_9 (f := fun x => F (x, w)) ((aux_sym_5369 x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ aux_sym_4628 := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ aux_sym_9057 := mem_ball_self (Real.exp_pos _)
  have aux_sym_10718 : ∀ w ∈ aux_sym_4628, ∀ᶠ x in 𝓝 0, AuxStruct77 K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => aux_sym_4354 w u x (mem_ball_zero_iff.1 v)
  have aux_sym_1654 := fun w u => aux_sym_8244 w 0 m0 (aux_sym_10718 w u).self_of_nhds
  have aux_sym_4651 : ∀ w ∈ aux_sym_4628, Tendsto (fun x => pt (K.Λ (aux_sym_225 (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (aux_sym_225 (F (0, w)))))) := fun w u =>
    ((d1 _ (aux_sym_1654 w u).1).2.2.tendsto.comp (aux_sym_1654 w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have aux_sym_421 : ∀ z ∈ aux_sym_4628, AuxStruct77 K (F (qParam 1 z, 0)) → aux_sym_5458 (m z) (pt (K.Λ (aux_sym_225 (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, aux_sym_7247, one_mul] using g2 z u 0 s
  have aux_sym_6886 : AuxNs11 e := aux_sym_233 H D e h _ (d1 _ (aux_sym_1654 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, of_complex_tendsto_lem_5 (aux_sym_4651 0 (h0 0 le_rfl)) (aux_sym_4651 w (h0 w i))
    (d1 _ (aux_sym_1654 w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((aux_sym_10718 0 (h0 0 le_rfl)).and ((aux_sym_10718 w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := aux_sym_1139 u.2.2 v
        exact (aux_sym_421 z hz u.1).to (of_complex_lem_683 H h w) (g2 z hz w u.2.1)))⟩
  have aux_sym_9160 : ∀ x ∈ aux_sym_9057, AuxStruct77 K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (aux_sym_4354 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := aux_sym_1139 u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, aux_sym_4369⟩ := (aux_sym_5369 _ u 0).2 (exp_ne_zero _)
    rw [aux_sym_4369]
    exact (iff_of_complex_lem_4 t0).2 (g1 z hz 0 (aux_sym_6886 _ (sub_nonneg.2 (aux_sym_2672.1 v))))
  exact ⟨aux_sym_6886, fun x => pt (K.Λ (aux_sym_225 (F (x, 0)))), fun x u => (d1 _ (aux_sym_8244 0 x u (aux_sym_9160 x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (aux_sym_8244 0 x u (aux_sym_9160 x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (aux_sym_8244 0 x u (aux_sym_9160 x u)).1).2.1.symm), fun z u => aux_sym_421 z u (aux_sym_9160 _ (aux_lem_15541.2 u))⟩
end aux_sym_4729.AuxNs475.aux_sym_9386
