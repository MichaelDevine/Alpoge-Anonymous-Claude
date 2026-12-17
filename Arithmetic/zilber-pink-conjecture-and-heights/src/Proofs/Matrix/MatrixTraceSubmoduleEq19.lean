import Proofs.MvPolynomial.MvpolyMatrixTrace17
import Proofs.Matrix.MatrixDetSubmodule45
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs3530.AuxNs6908
open Matrix Complex aux_sym_6671 aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_6671.aux_sym_298.MatrixDetNs28 AuxNs475
open scoped ComplexOrder MatrixOrder
variable {D : AuxStruct54} {y y₁ : aux_sym_3583 D.n ℝ} {u v : aux_sym_3583 D.n ℂ} {s t : ℂ}

theorem aux_sym_5284 (u v : aux_sym_3583 D.n ℂ) : aux_decl_12 D u v = u ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem aux_sym_1211 (u v : aux_sym_3583 D.n ℂ) : aux_decl_12 D u v = aux_decl_12 D v u := by rw [aux_sym_5284, aux_sym_5284, L.aux_eq_lem_3627]
theorem aux_sym_5270 (h : ∀ u, aux_decl_12 D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.det_ne_zero_lem_7 D.mem) (funext fun i => by
  simpa [aux_sym_5284] using h (Pi.single i 1))
theorem aux_sym_6198 (a x : aux_sym_3583 D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_sym_43 (y : aux_sym_3583 D.n ℝ) : star (aux_sym_135 y) = aux_sym_135 y := funext fun _ => conj_ofReal _
theorem aux_decl_436 (u v : aux_sym_3583 D.n ℂ) : (aux_decl_12 D (star u) (star v)).re = (aux_decl_12 D u v).re := by
  rw [← conj_re (aux_decl_12 D u v)]; simp [aux_sym_5284, aux_sym_9261, mulVec, dotProduct]
theorem aux_sym_3644 (h : D.aux_sym_905 y *ᵥ u = s • u) : D.aux_sym_905 y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, AuxStruct54.aux_sym_905, aux_sym_6198, aux_sym_43]
theorem aux_sym_8686 (h : D.aux_sym_905 y *ᵥ u = s • u) (k : D.aux_sym_905 y *ᵥ v = t • v) (n : s + t ≠ 0) : aux_decl_12 D u v = 0 := by
  have := complex_eq_lem_383 (D := D) (aux_sym_135 y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem aux_sym_9701 (y : aux_sym_3583 D.n ℝ) : (D.aux_sym_6532 y).map ofReal = -(aux_sym_9261 D.L ℂ * (1 + (D.aux_sym_905 y * D.aux_sym_905 y + D.aux_sym_905 y * D.aux_sym_905 y))) := by
  rw [AuxStruct54.aux_sym_6532, two_smul, L.complex_eq_lem_278, AuxStruct54.aux_sym_905, aux_eq_lem_5369, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem aux_sym_4182 (y : aux_sym_3583 D.n ℝ) (u v : aux_sym_3583 D.n ℂ) : u ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ v =
    -aux_decl_12 D u (v + (D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ v + D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ v)) := by
  simp only [aux_sym_9701, aux_sym_5284, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem aux_sym_233 (h : y ∈ D.X) (e : D.aux_sym_905 y *ᵥ v = s • v) (i : s * s = -1) : aux_sym_228 D y v = (aux_decl_12 D (star v) v).re ∧ 0 ≤ (aux_decl_12 D (star v) v).re := by
  have a : aux_sym_228 D y v = (aux_decl_12 D (star v) v).re := by
    rw [aux_sym_228, aux_sym_4182, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.aux_sym_5219 (aux_mem_lem_2691 h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
include hc ce
theorem aux_sym_288 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.aux_sym_905 y₁ *ᵥ v = I • v) :
    D.aux_sym_905 y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    aux_sym_9490 (E := (D.aux_sym_905 y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) aux_sym_1400 (aux_sym_8728 (aux_mem_lem_2691 h₁)) s v
  have e : ad D.L ℂ (aux_sym_135 y₁) *ᵥ v = I • v := e
  refine aux_sym_5336 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_8728 (aux_mem_lem_2691 h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.aux_sym_6328, L.aux_sym_5935, L.aux_sym_8511, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.aux_sym_905 y *ᵥ _)) ?_
  simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem le_of_complex_lem_59 (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : aux_sym_3583 D.n ℂ) : aux_sym_228 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ aux_sym_228 D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := aux_sym_187 hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have aux_sym_3055 := eq_of_complex_lem_819 (aux_mem_lem_2691 h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have aux_sym_8407 := aux_sym_3644 aux_sym_3055
  have u1 := eq_of_complex_lem_819 (aux_mem_lem_2691 h) e
  have h_step_13270 : star (-I) = I := by simp
  have h_step_27823 : star I = -I := by simp
  rw [h_step_13270] at aux_sym_8407
  have aux_sym_10729 := aux_sym_288 hc ce h₁ h aux_sym_8407
  have n : aux_decl_12 D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      aux_decl_12 D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [eq_of_complex_lem_231 y, aux_eq_lem_10497 aux_sym_10729, eq_of_complex_lem_231 y₁, aux_eq_lem_10497 aux_sym_8407]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [AuxStruct54.e2, L.aux_eq_lem_14178, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, complex_eq_lem_383, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (aux_sym_135 β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.aux_sym_5935, ← L.aux_sym_8511, x, Lie.aux_sym_6817, star_add, star_smul, aux_sym_43, aux_sym_43, h_step_27823]
    exact congrArg _ (by module)
  rw [(aux_sym_233 h₁ aux_sym_3055 aux_sym_1400).1, (aux_sym_233 h u1 aux_sym_1400).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have aux_sym_5336 : D.aux_sym_905 y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, AuxStruct54.aux_sym_905, shift r, show ad D.L ℂ _ *ᵥ star w = _ from aux_sym_8407, mulVec_smul]; module
  have c1 : D.aux_sym_905 y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, AuxStruct54.aux_sym_905, shift r, show ad D.L ℂ _ *ᵥ k = _ from aux_sym_5336, mulVec_smul]; module
  have d1 : D.aux_sym_905 y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, AuxStruct54.aux_sym_905, shift (aux_sym_3644 r), show ad D.L ℂ _ *ᵥ k = _ from aux_sym_5336, mulVec_smul, h_step_13270]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [AuxStruct54.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have aux_sym_1197 : ad D.L ℂ (aux_sym_135 β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.aux_sym_5219 hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have aux_sym_5555 : ∀ z, aux_decl_12 D (star k) (D.aux_sym_905 y₁ *ᵥ z) = 0 := fun z => by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_383, show ad D.L ℂ _ *ᵥ star k = _ from aux_sym_3644 aux_sym_5336]; simp
  rw [show (Lie.aux_sym_9137 D.L y₁ * (1 - ad D.L ℝ β ^ 2) : aux_sym_5046 D.n ℝ).map ofReal = (D.aux_sym_6532 y₁).map ofReal * (1 - ad D.L ℂ (aux_sym_135 β) * ad D.L ℂ (aux_sym_135 β)) by
    rw [aux_eq_lem_5369, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, aux_sym_4182, map_add, map_add, aux_sym_5555, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, complex_eq_lem_383, aux_sym_1197, ← aux_sym_43 β, ← aux_sym_6198, aux_sym_1197] at p1
  have aux_sym_7296 := aux_sym_3644 aux_sym_10729
  rw [h_step_27823] at aux_sym_7296
  have p2 := (aux_sym_233 h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, aux_sym_7296, smul_sub]) aux_sym_1400).2
  have aux_sym_838 := (aux_sym_233 h₁ d1 I_mul_I).2
  have q := aux_decl_436 u (D.e2 ξ *ᵥ star w)
  rw [aux_sym_1211 u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    aux_sym_1211 (D.e2 ξ *ᵥ star w), B] at p2
  have aux_sym_7635 : I + I ≠ 0 := by simp [← two_mul]
  have aux_sym_4725 : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, aux_sym_1211 w (star w), aux_sym_8686 aux_sym_3055 aux_sym_5336 (by simp), aux_sym_8686 aux_sym_3055 c1 aux_sym_4725, aux_sym_8686 (aux_sym_3644 aux_sym_5336) aux_sym_8407 (by simp),
    aux_sym_8686 (aux_sym_3644 aux_sym_5336) c1 (by simp), aux_sym_8686 (aux_sym_3644 c1) aux_sym_8407 (h_step_13270.symm ▸ aux_sym_7635), aux_sym_8686 (aux_sym_3644 c1) aux_sym_5336 (by simp), aux_sym_8686 (aux_sym_3644 c1) d1 (h_step_13270.symm ▸ aux_sym_7635),
    aux_sym_8686 (aux_sym_3644 d1) c1 (h_step_27823.symm ▸ aux_sym_4725), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem aux_sym_10015 : auxDef_13267 := fun D y h y₁ h₁ e => by
  have := aux_sym_233 h (eq_of_complex_lem_819 (aux_mem_lem_2691 h) e) aux_sym_1400
  linarith [le_of_complex_lem_59 hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem aux_sym_3795 {n : ℕ} {Q W Z : aux_sym_5046 n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', aux_sym_8407⟩ := b.exists_right_inv
  have aux_sym_6691 := mul_eq_one_comm.1 aux_sym_8407
  have aux_sym_5404 : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, aux_sym_8407, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + aux_sym_5404 * B * W * B', trace_mul_comm, ← mul_assoc, aux_sym_6691, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - aux_sym_6691 * Z * B' * B - Z * aux_sym_6691
theorem mid (aux_sym_2 : aux_sym_2962.aux_sym_6966) (aux_sym_8116 : aux_sym_2962.complexEventuallyNhdsDef_17) : auxDef_9717 := fun D => by
  obtain ⟨E, i, -⟩ := aux_sym_2 D
  obtain ⟨e1, e2, -⟩ := aux_sym_8116 D E i
  have aux_sym_7858 : ∀ A : aux_sym_5046 D.n ℂ, (∀ y ∈ D.X, A *ᵥ aux_sym_135 y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single j 1) from funext fun k => by
      simp [aux_sym_135, Pi.single_apply, apply_ite ofReal], ← L.eq_of_matrix_lem_759]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (linearMapComplexDef_12 _)))).2 h (i.2 _).1
  have aux_sym_755 : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have aux_sym_2758 : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have h_step_38518 : E.map ofReal * D.aux_sym_905 D.y₀ = D.aux_sym_905 D.y₀ := (e2 _).1.trans (by rw [← L.eq_of_matrix_lem_759, i.1 _ aux_mem_lem_1004]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have aux_sym_2291 : E * D.aux_sym_905 D.y₀ = D.aux_sym_905 D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) aux_sym_2758, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, h_step_38518, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.aux_sym_68 D.y₀ *ᵥ v = -(D.aux_sym_905 D.y₀ *ᵥ D.aux_sym_905 D.y₀ *ᵥ v) := fun v => by rw [aux_eq_lem_4368, complex_eq_lem_656]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + aux_decl_12 D u ((1 - E) *ᵥ x) +
      2⁻¹ * aux_decl_12 D u (D.aux_sym_905 D.y₀ *ᵥ D.aux_sym_905 D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (aux_decl_12 D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, aux_sym_5284, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.det_ne_zero_lem_7 D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.aux_sym_905 D.y₀ * A = A * D.aux_sym_905 D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.aux_sym_905 D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.aux_lem_10768 fun u v => by rw [← mulVec_mulVec, eq_of_complex_lem_819 D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have aux_sym_3336 : D.aux_sym_905 D.y₀ *ᵥ x = 0 := aux_sym_5270 fun u => by
    have := t (ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ u)
    rw [L.aux_eq_lem_5927, ← AuxStruct54.aux_sym_905, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.aux_sym_905 _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, AuxStruct54.aux_sym_905, aux_sym_1211 (_ *ᵥ u), aux_sym_1211 (_ *ᵥ u), complex_eq_lem_383, complex_eq_lem_383,
      aux_sym_8728 D.mem, mulVec_mulVec, ← AuxStruct54.aux_sym_905, mul_sub, ← aux_sym_2291, h_step_38518, aux_sym_1211 (-_)] at this
    simpa using this
  have aux_sym_741 : ∀ x, D.aux_sym_905 D.y₀ *ᵥ x = 0 → D.aux_sym_905 D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.aux_sym_905 D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.aux_eq_lem_5927 _ x).symm.trans ((congrArg _ h).trans L.aux_eq_zero_lem_1359))
  have a1 := aux_sym_741 x aux_sym_3336
  have a2 := aux_sym_741 (star x) (by rw [AuxStruct54.aux_sym_905, ← aux_sym_43, ← aux_sym_6198, ← AuxStruct54.aux_sym_905, aux_sym_3336, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * aux_sym_9261 D.L ℂ = -(aux_sym_9261 D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.aux_eq_lem_351 _)
  have h1 : (D.aux_sym_905 D.y₀)ᴴ * aux_sym_9261 D.L ℂ = -(aux_sym_9261 D.L ℂ * D.aux_sym_905 D.y₀) := by rw [AuxStruct54.aux_sym_905, h0, aux_sym_43]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * E := L.aux_lem_10768 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.trace_eq_lem_82, L.trace_eq_lem_82, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [AuxStruct54.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, aux_sym_755, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (aux_sym_9261 D.L ℂ), neg_mul, neg_neg]
    simp
  have aux_sym_2 : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [AuxStruct54.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, h_step_38518]
  have aux_sym_9551 := (cp E aux_sym_2291.symm).trans aux_sym_2
  have id := L.aux_eq_lem_10668 (D := D) D.mem
  have tr := t (star x)
  rw [aux_sym_3336, mulVec_zero, map_zero, mul_zero, add_zero, aux_sym_5284, L.trace_eq_lem_82, sub_mulVec, one_mulVec, L.aux_sym_6328, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have aux_sym_1323 := cm x
  have aux_sym_1492 := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine aux_sym_3795 (L.aux_sym_5219 (M := D.aux_sym_6532 D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have h_step_39042 := cp _ rfl
    rw [aux_sym_9701, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.aux_sym_905 D.y₀ = J, D.pm D.y₀ = P, aux_sym_9261 D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J h_step_39042 aux_sym_2291).mul_right (this J h_step_39042 aux_sym_2291)
      exact ((this _ p2 aux_sym_1492).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 aux_sym_1323)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have aux_sym_10146 : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + aux_sym_2758 - aux_sym_2 - aux_sym_9551
    have aux_sym_10046 : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [aux_sym_10046]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * aux_sym_10146 +
      K * c2.eq * A * N
  have aux_sym_7014 : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * aux_sym_2
  have aux_sym_619 : ∀ v, ad D.L ℂ x *ᵥ D.aux_sym_68 D.y₀ *ᵥ v = 0 := fun v => aux_sym_5270 fun u => by
    rw [complex_eq_lem_383, aux_sym_1211, ← eq_of_complex_lem_231, mulVec_mulVec, p1, aux_sym_7014, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.aux_eq_zero_lem_300 D.mem ?_)
  have aux_sym_2634 := aux_sym_7858 (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := aux_sym_187 hc ce aux_mem_lem_1004 h
    have k : ad D.L ℂ x *ᵥ aux_sym_135 β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (aux_sym_135 β))
      simp only [mulVec_add, aux_sym_619, mulVec_mulVec _ _ (D.pm _), aux_sym_7014, zero_mulVec, add_zero, AuxStruct54.aux_sym_905, complex_eq_lem_298, aux_iff_lem_462.1 b.1] at this
      rwa [aux_eq_lem_15104, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (aux_sym_135 β) = ad D.L ℂ (aux_sym_135 β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.aux_eq_lem_5927 x _).symm.trans ((congrArg _ k).trans L.aux_eq_zero_lem_1359))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (aux_sym_303 b).isUnit)
    rw [Lie.AuxNs3026, L.eq_of_matrix_lem_759, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← aux_eq_lem_5369] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (aux_sym_135 β))) = N * (1 + ad D.L ℂ (aux_sym_135 β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (aux_sym_135 β))) + N * c * N * (1 + ad D.L ℂ (aux_sym_135 β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (aux_sym_135 β)) + N * c, ← mulVec_mulVec, L.aux_eq_lem_10312, show ad D.L ℂ _ *ᵥ x = _ from aux_sym_3336, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - aux_sym_7014 + aux_sym_2634

end aux_sym_4729.AuxNs3530.AuxNs6908
