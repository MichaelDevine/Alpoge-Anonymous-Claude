import Proofs.Polynomial.PolyMatrixDet91

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.H
open Matrix Complex Filter Topology
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364 auxDef_10560 aux_sym_4497 aux_sym_5701 aux_sym_9538)
open N (AuxNs120 complexDef_122)
open N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4)
open aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 of_complex_lem_42 norm_eq_of_complex_lem_15 aux_eq_lem_1009 mem_of_subalgebra_complex_lem_2 aux_eq_lem_5899 complex_analytic_of_eventually_lem_3 aux_sym_9676)
open aux_sym_10665.P (aux_sym_8275 aux_eq_lem_10405 aux_sym_4150)
open U
open scoped N.aux_sym_10325
open aux_sym_10665.P (aux_decl_406 aux_sym_92 E aux_lem_6142 aux_lem_23687 aux_lem_28124 aux_lem_21281)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

theorem aux_le_lem_8275 {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : aux_sym_3583 m ℝ) i := by by_cases e : i = j <;> simp [e]
def aux_sym_7169 (y : aux_sym_3583 D.n ℝ) (v : aux_sym_3583 D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem le_of_complex_lem_96 {A B : aux_sym_5046 D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : aux_sym_3583 D.n ℂ) :
    aux_sym_7169 y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * aux_sym_7169 y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [aux_sym_7169, e1, e2, aux_sym_7169]
  linarith [(aux_sym_1771 hy).aux_lem_975 (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (aux_sym_1771 hy).aux_lem_21772 (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem complex_le_lem_32 (Z : aux_sym_3583 D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : aux_sym_3583 D.n ℂ) :
    aux_sym_7169 y (((σ : ℂ) • D.aux_sym_905 Z ^ 2 + I • D.aux_sym_905 Z) *ᵥ v) ≤ 4 * r * aux_sym_7169 y v := by
  have := le_of_complex_lem_96 hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.aux_eq_lem_14344, s, one_mul, ← mulVec_mulVec]
    exact ((aux_sym_1771 hy).aux_decl_381 Z _).trans ((mul_le_mul_of_nonneg_left ((aux_sym_1771 hy).aux_decl_381 Z u) ((aux_sym_1771 hy).aux_sym_4426 Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((aux_sym_1771 hy).aux_sym_4426 u))))
    (fun u => ((aux_sym_1771 hy).aux_decl_381 Z u).trans (mul_le_mul_of_nonneg_right a ((aux_sym_1771 hy).aux_sym_4426 u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.aux_sym_905 Z ^ 2 by
    rw [sq, N.MatrixDetNs5.aux_eq_lem_5369, ← aux_decl_370]; ext; simp, ← N.MatrixDetNs5.aux_eq_lem_5369] at this
theorem det_ne_zero_lem_13 {Z : aux_sym_3583 D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (aux_decl_406 (D.aux_sym_68 y) (D.e2 ((2 * I) • aux_sym_135 Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.aux_sym_68 y *ᵥ D.aux_sym_68 y *ᵥ u = D.aux_sym_68 y *ᵥ u := fun u => by rw [mulVec_mulVec, aux_sym_10665.P.aux_eq_lem_9013 hy]
  rw [aux_decl_406, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.aux_sym_68 y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • aux_sym_135 Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.aux_sym_905 Z ^ 2 + I • D.aux_sym_905 Z) by
    rw [AuxStruct54.e2, L.aux_sym_8511, smul_pow, mul_pow, I_sq, ← AuxStruct54.aux_sym_905]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (aux_sym_1771 hy).aux_sym_4426 Z
  have q := aux_le_lem_5906 (L.aux_sym_10142 hy)
  have aux_sym_7014 : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have aux_sym_5336 := complex_le_lem_32 hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.aux_sym_905 Z ^ 2 + I • D.aux_sym_905 Z) *ᵥ v = u at e1 aux_sym_5336
  have aux_sym_5555 := complex_le_lem_32 hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((aux_sym_1771 hy).aux_sym_4426 y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.aux_sym_905 y ^ 2 + I • D.aux_sym_905 y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.aux_sym_905 y ^ 2 + I • D.aux_sym_905 y = (-2 : ℂ) • D.aux_sym_68 y by rw [AuxStruct54.aux_sym_68]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at aux_sym_5555
  have a := (aux_sym_1771 hy).aux_sym_4426 (re ∘ v)
  have b := (aux_sym_1771 hy).aux_sym_4426 (im ∘ v)
  have aux_sym_3657 : aux_sym_7169 y v ≤ 0 := by
    have := aux_sym_5555.trans (mul_le_mul_of_nonneg_left aux_sym_5336 (by positivity))
    nlinarith [add_nonneg a b, show aux_sym_7169 y v = _ from rfl]
  rw [aux_sym_7169] at aux_sym_3657
  exact v0 (funext fun i => Complex.ext (congrFun ((aux_sym_1771 hy).aux_eq_zero_lem_1274 (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((aux_sym_1771 hy).aux_eq_zero_lem_1274 (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.AuxNs3719} {c : aux_sym_3583 a.m ℝ}
theorem det_norm_eq_of_complex_lem_2 (ζ : ℂ) : ‖aux_sym_5771 a c y ζ‖ = aux_decl_156 D y * ‖(aux_decl_406 (D.aux_sym_68 y) (G a c ζ)).det‖ := by
  rw [aux_sym_5771, aux_sym_10665.P.eq_of_complex_lem_1033, aux_sym_10665.P.aux_lem_5700, ← norm_mul, ← (aux_lem_6142 aux_sym_78 aux_sym_1524 hy).det (aux_lem_6142 aux_sym_78 aux_sym_1524 hy).aux_sym_92, aux_sym_10665.P.eq_of_complex_lem_149, aux_sym_6806]
theorem mem_of_complex_lem_5 {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, aux_sym_5771 a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, complexDef_122 D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (aux_decl_458 D).2.2.2.2
  have cG : Continuous (G a c) := aux_lem_23687.comp (f := fun ζ : ℂ => a.aux_sym_4347 (ζ • aux_sym_135 c)) (by simp only [eq_of_complex_lem_381]; fun_prop)
  have aux_sym_4629 : ∀ g, Continuous fun q => D.aux_sym_9256 (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (complex_analytic_lem_42 a c g y q).continuousAt
  have w : Continuous fun q : ℂ × aux_sym_3583 D.n ℝ => aux_sym_135 q.2 - G a c q.1 *ᵥ aux_sym_135 y :=
    (aux_lem_28124.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × aux_sym_3583 D.n ℝ | complexDef_122 D (G a c q.1) y q.2} := ((L.aux_lem_25823 _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((aux_lem_21281.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, complexDef_122 D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (aux_sym_8472 aux_sym_1524 aux_sym_6407 hy (aux_lem_6033 a c ζ) (aux_lem_22736 a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (aux_eq_lem_15475 a c).symm ▸ N.MatrixDetNs5.aux_lem_778 hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, aux_sym_8753⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖aux_sym_5771 a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖aux_sym_5771 a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((aux_sym_4629 (aux_sym_6806 D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp aux_sym_8753).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have aux_sym_1247 := ((((((aux_sym_4629 1).tendsto ζ).comp aux_sym_8753).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, h_step_7997, h_step_48764⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((aux_sym_1247.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← aux_sym_10146 hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((aux_sym_8753.comp h_step_7997.tendsto_atTop).prodMk_nhds h_step_48764) (.of_forall fun i => t (φ i))⟩
theorem aux_sym_9156 (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, complexDef_122 D (G a c ζ) y x :=
  a.pos (ζ • aux_sym_135 c) (fun j => by simpa [aux_sym_135] using mul_nonneg h (c0 j)) y hy
omit hy

theorem aux_sym_7026 : auxDef_8298 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [aux_eq_lem_9594] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have h_step_5294 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := mem_of_complex_lem_5 hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (aux_sym_9156 hy (aux_le_lem_8275 j) _ (by simpa using k)).elim fun _ t => aux_ne_zero_lem_104 hy t) fun k => by
        rw [← norm_ne_zero_iff, det_norm_eq_of_complex_lem_2 hy, G, eq_of_complex_lem_381, aux_eq_lem_2294, show (I * (2 * ζ.im : ℝ)) • aux_sym_135 (aux_sym_3459 (a.N j)) =
          (2 * I) • aux_sym_135 (ζ.im • aux_sym_3459 (a.N j)) from funext fun i => by simp only [aux_sym_135, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (aux_lt_lem_1105 hy).ne' (norm_ne_zero_iff.2 (det_ne_zero_lem_13 hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((aux_sym_1771 hy).aux_sym_4426 (aux_sym_3459 (a.N j))))
        rw [N.A.aux_eq_lem_14344]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => aux_lem_340 (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => aux_sym_489 y (G a (Pi.single j 1) z), fun t => ‖aux_sym_5771 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / aux_decl_156 D y,
    (aux_lem_7330 hy j).atTop_div_const (aux_lt_lem_1105 hy), ?_, fun f hf z m => (complex_analytic_lem_40 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(aux_lem_22086 a j z).subst (motive := fun g => complexDef_122 D g y _) (T' z m), by
      rw [← aux_lem_22086, aux_sym_10146 hy (T' z m), div_mul_cancel₀ _ (aux_lt_lem_1105 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have h_step_52365 : δ ≤ 1 := by nlinarith
  have k := norm_le_of_complex_lem_155 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have aux_sym_5336 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have aux_sym_5555 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at aux_sym_5336
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_eq_lem_141] at k
  refine (le_div_iff₀ (aux_lt_lem_1105 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (aux_lt_lem_1105 hy).le) k)
  push_cast
  nlinarith⟩
theorem aux_lem_2394 : auxDef_13988 := fun _ _ _ => aux_sym_7026

end aux_sym_6671.aux_sym_10278.H
