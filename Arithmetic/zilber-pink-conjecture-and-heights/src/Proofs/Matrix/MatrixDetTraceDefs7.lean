import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixSubmoduleLinearMapEq25
import Proofs.Polynomial.PolyMatrixTraceEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs2096
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxNs4837
variable {D : AuxStruct54} {W : Submodule ℝ (aux_sym_3583 D.n ℝ)} {N : ℝ} {e : aux_sym_5046 D.n ℝ} {w t y : aux_sym_3583 D.n ℝ}

structure aux_sym_1158 (D : AuxStruct54) (W : Submodule ℝ (aux_sym_3583 D.n ℝ)) (N : ℝ) (e : aux_sym_5046 D.n ℝ) : Prop where
  mem : ∀ w, e *ᵥ w ∈ W
  aux_sym_4253 : ∀ w, ∀ z ∈ W, (e *ᵥ w) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = N * (w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z)
  nd : ∀ w ∈ W, (∀ z ∈ W, w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = 0) → w = 0
theorem aux_sym_1158.aux_sym_35 (h : aux_sym_1158 D W N e) (m : w ∈ W) : e *ᵥ w = N • w := sub_eq_zero.1 (h.nd _ (sub_mem (h.mem w) (W.smul_mem _ m))
  fun _ k => by rw [sub_dotProduct, h.aux_sym_4253 w _ k, smul_dotProduct, smul_eq_mul, sub_self])
theorem aux_sym_1158.aux_decl_411 (h : aux_sym_1158 D W N e) (k : ∀ z ∈ W, ad D.L ℝ t *ᵥ z ∈ W) : Commute e (ad D.L ℝ t) := ext_iff_mulVec.2 fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.1 (h.nd _ (sub_mem (h.mem _) (k _ (h.mem z))) fun u m => by
    rw [sub_dotProduct, h.aux_sym_4253 _ u m, aux_eq_lem_8861, aux_eq_lem_8861, h.aux_sym_4253 _ _ (k u m), mul_neg, sub_self])
theorem aux_sym_1158.aux_sym_5344 (h : aux_sym_1158 D W N e) (k : ∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) : Commute e (aux_sym_2332 D.L y) :=
  (Commute.one_right e).add_right (((h.aux_decl_411 k).pow_right 2).smul_right _)
theorem trace_eq_zero_lem_20 {n : ℕ} {Q M M' : aux_sym_5046 n ℝ} (h : Q.PosDef) (s : Mᵀ * Q = Q * M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', -, e1, e2, -⟩ := aux_lem_15494 (T := 1) h (by rw [transpose_one, one_mul, mul_one])
  have aux_sym_7858 := mul_eq_one_comm.1 e1
  have aux_sym_755 : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, aux_sym_7858, transpose_one]
  rw [show (M' * M).trace = ((P' * M * P)ᴴ * (P' * M * P)).trace by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      show Pᵀ * (Mᵀ * P'ᵀ) * (P' * M * P) = P' * (M' * M) * P by
        linear_combination (norm := noncomm_ring) Pᵀ * s * M * P - Pᵀ * Mᵀ * e2 * M * P + Pᵀ * e2 * M' * M * P +
          aux_sym_755 * P' * M' * M * P, trace_mul_cycle, e1, one_mul]]
  exact ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    linear_combination (norm := noncomm_ring) P * trace_conjTranspose_mul_self_eq_zero_iff.1 z * P' - e1 * M * P * P' -
      M * e1⟩
theorem trace_eq_zero_lem_19 (h : y ∈ aux_sym_8060 D.L) {r : aux_sym_5046 D.n ℝ} (s : rᵀ * aux_sym_9137 D.L y = aux_sym_9137 D.L y * r) (i : r * r = r) (x : aux_sym_3583 D.n ℝ) :
    (ad D.L ℝ (aux_sym_2332 D.L y *ᵥ x) * ad D.L ℝ x * r).trace ≤ 0 ∧
      ((ad D.L ℝ (aux_sym_2332 D.L y *ᵥ x) * ad D.L ℝ x * r).trace = 0 → ad D.L ℝ x * r = 0) := by
  have a := aux_lem_19859 h.1 (aux_sym_2332 D.L y *ᵥ x)
  rw [aux_decl_268 h] at a
  have k := trace_eq_zero_lem_20 (M := ad D.L ℝ x * r) (M' := -(r * ad D.L ℝ (aux_sym_2332 D.L y *ᵥ x))) (aux_lem_13689 h) (by
    rw [transpose_mul]
    simp only [aux_sym_9137] at s ⊢
    linear_combination (norm := noncomm_ring) -(rᵀ * aux_eq_lem_351 (L := D.L) x * aux_sym_2332 D.L y) - rᵀ * aux_sym_9261 D.L ℝ * a -
      s * ad D.L ℝ (aux_sym_2332 D.L y *ᵥ x))
  rwa [neg_mul, trace_neg, neg_nonneg, neg_eq_zero, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, i, ← mul_assoc] at k

theorem aux_sym_216 {U V : aux_sym_5898 D.n} (aux_sym_1670 : D.aux_sym_5787 U y) (aux_sym_599 : D.aux_sym_5787 V y) (le : V ≤ U)
    (id : ∀ x ∈ aux_sym_4713 U, ∀ z ∈ aux_sym_4713 V, ad D.L ℝ x *ᵥ z ∈ aux_sym_4713 V) (pf : D.aux_sym_1508 V = V) {p T : aux_sym_5046 D.n ℝ} {d : ℝ} (aux_sym_3759 : N ≠ 0)
    (d0 : d ≠ 0) (E : aux_sym_1158 D (aux_sym_4713 U) N e) (P : aux_sym_1158 D (aux_sym_4713 V) 1 p) (hT : ∀ a b, a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ T *ᵥ b =
      d * (ad D.L ℝ (e *ᵥ a) * ad D.L ℝ (e *ᵥ b) * p).trace) : p * T = T ∧ (∀ c, T *ᵥ c = 0 → p *ᵥ c = 0) ∧
    Tᵀ * aux_sym_9137 D.L y = aux_sym_9137 D.L y * T ∧ ∀ μ x, x ≠ 0 → T *ᵥ x = μ • x → |μ| ≤ |d| * N ^ 2 := by
  have h : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ aux_sym_1670.1
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℝ) h).isUnit
  have l := aux_sym_2070.2 le
  have c1 := fun a => P.aux_decl_411 (id _ (E.mem a))
  have c2 := P.aux_sym_5344 (aux_sym_10238 aux_sym_599.2.2)
  have aux_sym_10146 := E.aux_sym_5344 (aux_sym_10238 aux_sym_1670.2.2)
  have aux_sym_6198 : ∀ a b, a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ p *ᵥ b = (p *ᵥ a) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ b := fun a b => by
    rw [aux_eq_lem_3627 _ b, ← one_mul (b ⬝ᵥ _), ← P.aux_sym_4253 b _ (P.mem a), aux_eq_lem_3627 (p *ᵥ b), P.aux_sym_4253 a _ (P.mem b), one_mul]
  have ii : p * p = p := ext_iff_mulVec.2 fun a => by rw [← mulVec_mulVec, P.aux_sym_35 (P.mem a), one_smul]
  have aux_sym_7014 : ∀ a, ad D.L ℝ (e *ᵥ p *ᵥ a) * p = ad D.L ℝ (e *ᵥ a) * p := fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec b, ← mulVec_mulVec b]
    refine sub_eq_zero.1 (P.nd _ (sub_mem (id _ (E.mem _) _ (P.mem b)) (id _ (E.mem _) _ (P.mem b))) fun z m => ?_)
    have k := id _ (l (P.mem b)) z m
    rw [sub_dotProduct, aux_eq_lem_10312, aux_eq_lem_10312 (e *ᵥ a), neg_dotProduct, neg_dotProduct, aux_eq_lem_8861, aux_eq_lem_8861, E.aux_sym_4253 _ _ (l k),
      E.aux_sym_4253 _ _ (l k), P.aux_sym_4253 _ _ k, one_mul, sub_self]
  have t1 : p * T = T := u.mul_left_cancel (aux_lem_10768 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_6198, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _),
      ← (c1 b).eq, ← mul_assoc (ad D.L ℝ _), ← mul_assoc (ad D.L ℝ _), aux_sym_7014])
  have t2 : T * p = T := u.mul_left_cancel (aux_lem_10768 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _), aux_sym_7014])
  have aux_sym_1323 : ∀ a b, a ⬝ᵥ aux_sym_9137 D.L y *ᵥ b = -((aux_sym_2332 D.L y *ᵥ a) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ b) := fun a b => by
    rw [aux_sym_9137, ← aux_eq_lem_3989 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s : pᵀ * aux_sym_9137 D.L y = aux_sym_9137 D.L y * p := aux_lem_10768 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, aux_sym_1323, aux_sym_1323, aux_sym_6198, mulVec_mulVec a p, c2.eq,
      mulVec_mulVec a]
  have g : ∀ x ∈ aux_sym_4713 V, x ⬝ᵥ aux_sym_9137 D.L y *ᵥ T *ᵥ x =
      d * N ^ 2 * -(ad D.L ℝ (aux_sym_2332 D.L y *ᵥ x) * ad D.L ℝ x * p).trace := fun x m => by
    rw [aux_sym_1323, hT, mulVec_mulVec, aux_sym_10146.eq, ← mulVec_mulVec, E.aux_sym_35 (l m), mulVec_smul, aux_sym_8511, aux_sym_8511, smul_mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  refine ⟨t1, fun c z => P.nd _ (P.mem c) fun x m => ?_, aux_lem_10768 fun a b => ?_, fun μ x x0 k => ?_⟩
  · have k := g _ (P.mem c)
    rw [mulVec_mulVec c T, t2, z, mulVec_zero, dotProduct_zero] at k
    replace k := (trace_eq_zero_lem_19 h s ii _).2 (neg_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left (mul_ne_zero d0 (pow_ne_zero 2 aux_sym_3759))))
    refine (toBilin'_apply' _ _ _).symm.trans ((aux_lem_31391 (W := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℝ) (p *ᵥ c)))).2
      (fun v a => ?_) m)
    rw [← pf] at a
    induction a using Submodule.span_induction with
    | mem v a =>
      obtain ⟨a, a1, b, -, rfl⟩ := a
      refine (toBilin'_apply' _ _ _).trans (neg_eq_zero.1 ?_)
      rw [← aux_eq_lem_7051, ← aux_eq_lem_8861, aux_eq_lem_10312, ← one_smul ℝ (aux_sym_8218 a), ← P.aux_sym_35 (aux_sym_7515 a1), mulVec_mulVec, k, zero_mulVec, neg_zero,
        zero_dotProduct]
    | zero => exact (show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero).symm ▸ zero_mem _
    | add v w _ _ a b => exact (aux_eq_lem_16176 v w).symm ▸ add_mem a b
    | smul r w _ a => exact (show aux_sym_8218 (r • w) = (r : ℝ) • aux_sym_8218 w from funext fun i => Rat.cast_mul _ _).symm ▸
        Submodule.smul_mem _ _ a
  · have k : ∀ a, ad D.L ℝ (e *ᵥ aux_sym_2332 D.L y *ᵥ a) = aux_sym_2332 D.L y * ad D.L ℝ (e *ᵥ a) * aux_sym_2332 D.L y := fun a => by
      rw [mulVec_mulVec, aux_sym_10146.eq, ← mulVec_mulVec, (aux_lem_19859 h.1).aux_eq_lem_13733 (aux_eq_lem_5418 h.1)]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, aux_sym_1323 a, aux_sym_9137, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, aux_eq_lem_3627, hT, hT, k, k, mul_assoc (_ * ad D.L ℝ (e *ᵥ a)), mul_assoc (_ * ad D.L ℝ (e *ᵥ a)),
      trace_mul_comm (_ * ad D.L ℝ (e *ᵥ a)) (_ * _ * _), mul_assoc _ p, (c2.mul_right (c1 a)).eq]
    simp only [mul_assoc]
  obtain rfl | aux_sym_3731 := eq_or_ne μ 0
  · rw [abs_zero]; positivity
  have a := g x (((aux_sym_4713 V).smul_mem_iff aux_sym_3731).1 (by rw [← k, ← t1, ← mulVec_mulVec]; exact P.mem _))
  have b := (trace_eq_zero_lem_19 h s ii x).1
  have c := (trace_eq_zero_lem_19 h (r := 1 - p) (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, s, one_mul, mul_one])
    (by rw [sub_mul, mul_sub p, ii, one_mul, mul_one, sub_self, sub_zero]) x).1
  have o := (aux_lem_13689 h).dotProduct_mulVec_pos x0
  rw [mul_sub, mul_one, trace_sub, ← trace_eq_lem_82, ← neg_eq_iff_eq_neg.2 (aux_sym_1323 x x)] at c
  rw [star_trivial] at o
  rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at a
  refine le_of_mul_le_mul_right ?_ o
  rw [← abs_of_pos o, ← abs_mul, a, abs_of_pos o, abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (neg_nonneg.2 b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem aux_sym_407 : auxDef_9569 := by
  intro D
  refine ⟨((aux_sym_9261 D.L ℤ).det.natAbs + 3) * D.n, fun U V y N aux_sym_1670 aux_sym_599 le id pf aux_sym_9054 => ?_⟩
  obtain ⟨v, aux_sym_2167⟩ := aux_sym_2902.aux_exists_lem_143 aux_sym_9054
  obtain ⟨M, w, aux_sym_9569⟩ := aux_exists_lem_403 aux_sym_599
  have M0 : (M : ℝ) ≠ 0 := (aux_sym_2902.aux_sym_463.aux_decl_421 aux_sym_9569).ne'
  have E : aux_sym_1158 D (aux_sym_4713 U) N (aux_sym_3459 v) := ⟨aux_sym_2902.aux_sym_463.aux_decl_233 aux_sym_2167, fun a _ m => aux_sym_2902.aux_sym_463.aux_decl_287 aux_sym_2167 a m, aux_eq_zero_lem_1310 aux_sym_1670⟩
  have P0 : aux_sym_1158 D (aux_sym_4713 V) M (aux_sym_3459 w) := ⟨aux_sym_2902.aux_sym_463.aux_decl_233 aux_sym_9569, fun a _ m => aux_sym_2902.aux_sym_463.aux_decl_287 aux_sym_9569 a m, aux_eq_zero_lem_1310 aux_sym_599⟩
  have P : aux_sym_1158 D (aux_sym_4713 V) 1 ((M : ℝ)⁻¹ • aux_sym_3459 w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.aux_sym_4253 a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have aux_sym_638 : ∀ S : aux_sym_5046 D.n ℤ, (aux_sym_3459 S * ((M : ℝ)⁻¹ • aux_sym_3459 w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (aux_sym_2902.aux_sym_463.trace_eq_lem_80 _)
  generalize (M : ℝ)⁻¹ • aux_sym_3459 w = p at P aux_sym_638
  replace id : ∀ x ∈ aux_sym_4713 U, ∀ z ∈ aux_sym_4713 V, ad D.L ℝ x *ᵥ z ∈ aux_sym_4713 V := mem_of_submodule_lem_51 fun x a z b => aux_sym_7515 (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : aux_sym_5046 D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (aux_sym_3459 v *ᵥ a) * ad D.L ℝ (aux_sym_3459 v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (aux_sym_5248 D.L ℝ ∘ₗ (aux_sym_3459 v).mulVecLin) (aux_sym_5248 D.L ℝ ∘ₗ (aux_sym_3459 v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (aux_sym_3459 v *ᵥ Pi.single i 1) = aux_sym_3459 (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [aux_eq_lem_3001]
      exact congrArg _ (funext fun j => by simp [aux_sym_8218, aux_sym_7755])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (aux_sym_3459 v *ᵥ Pi.single i 1) * ad D.L ℝ (aux_sym_3459 v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.aux_sym_35, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (aux_sym_9078.AuxNs1214.trace_lem_8 _ p _ c (aux_sym_638 _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have aux_sym_8706 : aux_sym_3459 (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℝ := rfl
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_216 aux_sym_1670 aux_sym_599 le id pf (T := aux_sym_3459 ((aux_sym_9261 D.L ℤ).adjugate * of g)) (d := (aux_sym_9261 D.L ℤ).det)
    (aux_sym_2902.aux_sym_463.aux_decl_421 aux_sym_2167).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (det_ne_zero_lem_7 D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← aux_sym_8706, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show aux_sym_3459 (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (aux_sym_9261 D.L ℤ).adjugate * of g = T, (aux_sym_9261 D.L ℤ).det = d at t1 t2 aux_sym_9222 aux_sym_8421 ⊢
  have aux_sym_6691 : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, aux_sym_6544⟩ := aux_sym_9078.AuxNs1214.aux_decl_591 T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans aux_sym_6691))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (aux_sym_9078.AuxNs1214.aux_sym_7358 _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := aux_lem_15494 (aux_lem_13689 (connectedComponentIn_subset _ _ aux_sym_1670.1)) aux_sym_9222
      have aux_sym_7858 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have aux_sym_755 := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (aux_sym_3459 T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at aux_sym_755
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, aux_sym_7858, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at aux_sym_755
      rw [← mul_right_cancel₀ hi aux_sym_755, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (aux_sym_8421 _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, aux_sym_7858, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, aux_sym_7858, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have aux_sym_9739 : ∀ k c, aux_sym_3459 T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (aux_sym_3459 T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, aux_iff_lem_1369.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [aux_eq_lem_7136, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.aux_sym_4253 (aux_sym_8218 (aux_sym_7755 (((N' : ℤ) • (1 : aux_sym_5046 D.n ℤ) - T * S) *ᵥ a))) _ (aux_sym_7515 m)
    rw [aux_sym_9739 k _ (by rw [aux_eq_lem_7136, mulVec_mulVec, ← map_pow, ← map_mul, aux_sym_6544, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      aux_sym_122.aux_eq_lem_5730, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [aux_sym_7755])).trans (Rat.cast_eq_zero.1 e.symm)

end aux_sym_6671.H.AuxNs2096
