import Proofs.MvPolynomial.MvpolyPolyMatrix216
import Proofs.Matrix.MatrixTraceSubmodule6
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixComplexFilter8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs4467
open Matrix Complex Filter Topology aux_sym_6671.L
open NormedSpace (exp)
variable {D : AuxStruct54} {e : aux_sym_5046 D.n ℝ} {y : aux_sym_3583 D.n ℝ}

theorem aux_decl_177 (a w : aux_sym_3583 D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (aux_sym_9261 D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * aux_sym_9261 D.L ℂ =
      aux_sym_9261 D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * aux_eq_lem_351 (L := D.L) a -
      (ad D.L ℂ w)ᵀ * aux_eq_lem_351 (L := D.L) a * ad D.L ℂ a + aux_eq_lem_351 (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (aux_sym_9261 D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem aux_eq_lem_16134 {n : ℕ} (i : Fin n) : (Pi.single i 1 : aux_sym_3583 n ℂ) = aux_sym_135 (Pi.single i 1) := funext fun j => by
  simp [aux_sym_135, Pi.single_apply, apply_ite ofReal]
theorem aux_lem_8565 {u v : ℝ → aux_sym_3583 D.n ℂ} {u' v' : aux_sym_3583 D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem aux_decl_367 {P : aux_sym_3583 D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (aux_sym_135 x)) (Z : aux_sym_3583 D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → aux_sym_3583 D.n ℂ, u 0 = aux_sym_135 x ∧ HasDerivAt u (ad D.L ℂ (aux_sym_135 Z) *ᵥ aux_sym_135 x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => aux_sym_135 (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (aux_sym_3501 _ x (linearMapComplexDef_12 _)).congr_deriv (aux_eq_lem_7300 Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_exp_lem_8 _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← aux_sym_8511]; exact exp_mem_lem_9 _ m.1⟩).eventually m.2⟩
variable (y) in
def auxDef_3015 : Set (aux_sym_3583 D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (aux_sym_135 x) *ᵥ w + ad D.L ℂ (aux_sym_135 x) *ᵥ ad D.L ℂ (aux_sym_135 x) *ᵥ w = 0}
theorem complex_mem_lem_40 (Z : aux_sym_3583 D.n ℝ) : ∀ w ∈ auxDef_3015 y, ad D.L ℂ (aux_sym_135 Z) *ᵥ w ∈ auxDef_3015 y := fun w m =>
  (aux_decl_367 (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := aux_lem_8565 d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (aux_lem_8565 d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (aux_sym_135 Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem mem_of_complex_eventually_lem_2 {g : aux_sym_5046 D.n ℂ} (a : N.AuxNs120 D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.complexDef_122 D g x x) (Z : aux_sym_3583 D.n ℝ) :
    g *ᵥ aux_sym_135 Z - aux_sym_135 Z ∈ auxDef_3015 y := by
  refine (aux_decl_367 (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact aux_sym_10408.wt (aux_lem_30361 (aux_sym_10142 m.1)) (by rw [aux_sym_10408, ← aux_eq_lem_15987]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (aux_sym_135 Z) *ᵥ aux_sym_135 x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((aux_lem_8565 d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ aux_sym_135 Z - aux_sym_135 Z)) (aux_decl_171 (aux_lem_30361 (aux_sym_10142 m)) (W := ad D.L ℂ (aux_sym_135 x - g *ᵥ aux_sym_135 x)) (by
    rw [← complex_eq_lem_507, aux_decl_427, smul_mulVec, z, aux_eq_lem_14178])).2.1
  have r : I • ad D.L ℂ (aux_sym_135 x) *ᵥ ad D.L ℂ (g *ᵥ aux_sym_135 Z - aux_sym_135 Z) *ᵥ g *ᵥ aux_sym_135 x = -(ad D.L ℂ (g *ᵥ aux_sym_135 Z - aux_sym_135 Z) *ᵥ g *ᵥ aux_sym_135 x) := by
    have z := congrArg (ad D.L ℂ (aux_sym_135 Z) *ᵥ ·) z
    simp only [aux_eq_lem_5927, aux_sym_6328, aux_sym_10576.aux_sym_1028 a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ aux_sym_135 Z - aux_sym_135 Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ aux_sym_135 x = ad D.L ℂ (aux_sym_135 x - g *ᵥ aux_sym_135 x) *ᵥ w - ad D.L ℂ (aux_sym_135 x) *ᵥ w by
    rw [aux_sym_6328, sub_mulVec, aux_eq_lem_10312 w]; abel] at r
  have r := congrArg (ad D.L ℂ (aux_sym_135 x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (complex_eq_lem_155 (aux_sym_10142 m))
  simp only [complexDef_267, aux_decl_427, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (aux_sym_135 x - g *ᵥ aux_sym_135 x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (aux_sym_135 x) *ᵥ q + I • ad D.L ℂ (aux_sym_135 x) *ᵥ ad D.L ℂ (aux_sym_135 x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : submoduleDef_111 D e)
include h
theorem aux_sym_9789 : aux_sym_9224 D (e.map ofReal) := (aux_sym_119 h).map ofRealHom
theorem aux_sym_407 (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (aux_sym_3583 D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (aux_sym_135 Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (aux_sym_135 y) *ᵥ w + ad D.L ℂ (aux_sym_135 y) *ᵥ ad D.L ℂ (aux_sym_135 y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (aux_sym_3583 D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, linearMapComplexDef_12 _ v ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (aux_sym_135 y) * ad D.L ℂ w) +
      ad D.L ℂ (aux_sym_135 y) * ad D.L ℂ (aux_sym_135 y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, aux_eq_lem_10312 w, aux_eq_lem_16134, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, aux_decl_177, add_zero, trace_smul, trace_zero, ← trace_eq_lem_82] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : aux_decl_187 D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (aux_lem_2630 (aux_sym_10142 hy)).1.le ((aux_eq_lem_12938 hy).ge p)
    obtain ⟨Y, -, r, -⟩ := exp_eq_zero_lem_11 (aux_sym_10142 hy) q
    exact r ▸ (N.MatrixComplexNs6.aux_lem_21744.1 _ _).2.1 S (fun v a w p => by
      rw [← aux_lem_28124, ← aux_eq_lem_7300, AuxStruct54.aux_sym_905, aux_eq_lem_8861, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (aux_sym_9789 h).aux_sym_9261, ← mulVec_mulVec]
theorem aux_eq_lem_1708 (hy : y ∈ D.X) : e.map ofReal *ᵥ aux_sym_135 y = aux_sym_135 y := by rw [← eq_of_matrix_lem_759, h.1 y hy]
theorem aux_eq_lem_7527 (hy : y ∈ D.X) : e.map ofReal * D.aux_sym_68 y = D.aux_sym_68 y := by
  rw [AuxStruct54.aux_sym_68, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, AuxStruct54.aux_sym_905, ← (aux_sym_9789 h).ad, aux_eq_lem_1708 h hy]
theorem aux_sym_4629 (c : aux_sym_8668 D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := aux_eq_lem_7527 h m'
  have aux_sym_9789 := aux_sym_9789 h
  have aux_sym_4639 : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [aux_sym_273 h]; rfl)
  have id := fun W => aux_sym_407 h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : aux_sym_9224 D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * aux_sym_9789 (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : aux_sym_9224 D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.aux_sym_68 c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.aux_sym_68 c.y).map c.σ - g * o - i' * (D.aux_sym_68 c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (aux_sym_135 Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [AuxStruct54.aux_sym_68, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        AuxStruct54.aux_sym_905, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, aux_sym_4639] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - aux_sym_9789.aux_lem_290 c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem aux_sym_8116 : complexEventuallyNhdsDef_17 := fun D e h => ⟨aux_sym_273 h, fun x => ⟨((aux_sym_9789 h).ad x).symm, (aux_sym_9789 h x).trans ((aux_sym_9789 h).ad x).symm⟩, aux_sym_4629 h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.complexDef_122, N.complexDef_122, ← aux_eq_lem_1708 h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (aux_sym_9789 h _)).add_left ((Commute.pow_left (aux_sym_9789 h _) 2).smul_left _)
    have k : ∀ g, D.aux_sym_68 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.aux_sym_68 D.y₀ =
        D.aux_sym_68 D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.aux_sym_68 D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.aux_sym_68 D.y₀ * g * c * D.aux_sym_68 D.y₀ - D.aux_sym_68 D.y₀ * g * D.e2 (D.co D.y₀ y) * aux_eq_lem_7527 h aux_mem_lem_1004
    rw [AuxStruct54.aux_sym_9256, AuxStruct54.aux_sym_9256, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, aux_eq_lem_16134]
      exact aux_sym_407 h hy (neg_ne_zero.2 I_ne_zero) complex_mem_lem_40 (fun w m => m.self_of_nhdsWithin hy) _ (mem_of_complex_eventually_lem_2 a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * aux_sym_9261 D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (det_ne_zero_lem_7 D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, aux_sym_10576.aux_sym_9261 a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (aux_sym_9789 h).aux_sym_9261, ← mul_assoc, ← transpose_mul, z]⟩⟩

end aux_sym_6671.aux_sym_2962.AuxNs4467
