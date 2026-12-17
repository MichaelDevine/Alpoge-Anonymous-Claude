import Proofs.Matrix.MatrixTraceFinrank17
import Proofs.Matrix.MatrixDetSubmoduleEqZero4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A Filter Topology
open NormedSpace (exp)
open W (aux_sym_11009)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_decl_406 E aux_sym_4150)
open N (AuxNs120 complexDef_122)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : aux_sym_5046 a R} {B : aux_sym_5046 b R}
def AuxNs1221 (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (aux_sym_5046 a R × aux_sym_5046 b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem aux_lem_28311 (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem aux_eq_lem_14783 : (1 : aux_sym_5046 a R) * φ = φ * (1 : aux_sym_5046 b R) := (AuxNs1221 φ).one_mem
theorem aux_eq_lem_2081 (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem aux_lem_7356 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (AuxNs1221 φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem aux_eq_lem_3490 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem aux_eq_lem_11273 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem aux_eq_lem_6751 (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact aux_lem_7356 h h
theorem aux_sym_6373 (h : A * φ = φ * B) (v : aux_sym_3583 b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem aux_sym_3853 [CharZero R] {D : AuxStruct54} (l : aux_sym_3583 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : aux_sym_3583 D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ aux_sym_9261 D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, aux_eq_zero_lem_300 D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [aux_eq_lem_10312, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, aux_eq_lem_8861, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem exp_mem_of_subalgebra_lem {a b : ℕ} {A : aux_sym_5046 a ℝ} {B : aux_sym_5046 b ℝ} (S : Subalgebra ℝ (aux_sym_5046 a ℝ × aux_sym_5046 b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem aux_sym_9828 {n : ℕ} (Z : aux_sym_3583 n ℂ) : ∃ u v, Z = aux_sym_135 u + I • aux_sym_135 v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def aux_sym_4569 {n : ℕ} (G : ℝ → aux_sym_5046 n ℂ) (A : aux_sym_5046 n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : aux_sym_5046 n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem det_trace_lem {n : ℕ} {M : ℝ → aux_sym_5046 n ℂ} {A : aux_sym_5046 n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem aux_sym_8108 {n : ℕ} {G : ℝ → aux_sym_5046 n ℂ} {A P M : aux_sym_5046 n ℂ} (d : aux_sym_4569 G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (aux_decl_406 P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  det_trace_lem (by rw [d.1, one_mul, aux_sym_10665.P.aux_eq_lem_16056 e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem aux_sym_2745 {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem exp_lem_68 {n : ℕ} (A : aux_sym_5046 n ℝ) : aux_sym_4569 (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => aux_sym_2962.AuxNs4467.aux_sym_9322 A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : aux_sym_3583 D.n ℝ} {q : ℝ} {x y : aux_sym_3583 H.n ℝ}
theorem complex_deriv_lem_113 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {G : ℝ → aux_sym_5046 D.n ℂ} {Z : aux_sym_3583 D.n ℂ} (d : aux_sym_4569 G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.aux_sym_9256 (G t) y) (-(I / 2) * (aux_sym_135 D.y₀ ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := aux_sym_10665.P.aux_sym_7565 aux_lem_6194 aux_lem_11768 hy
  simp only [aux_sym_10665.P.eq_of_complex_lem_1033]
  convert aux_sym_8108 d (by rw [e, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150, e, trace_eq_lem_82]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.aux_sym_905 D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((aux_sym_9261 D.L ℂ)⁻¹ * M).trace) (show (D.aux_sym_905 D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * aux_sym_9261 D.L ℂ =
      -(aux_sym_9261 D.L ℂ * (ad D.L ℂ W * D.aux_sym_905 D.y₀ ^ 2)) by
        simp only [AuxStruct54.aux_sym_905, sq, transpose_mul, mul_assoc, aux_eq_lem_351, aux_sym_10665.P.aux_sym_5116 (aux_eq_lem_351 _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ aux_sym_10665.P.aux_sym_5271] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ aux_sym_10665.P.aux_sym_5271, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [AuxStruct54.aux_sym_68, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [AuxStruct54.aux_sym_905]; ring

structure aux_sym_9407 (H D : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : aux_sym_3583 D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  aux_sym_7755 : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  aux_sym_9261 : φᵀ * aux_sym_9261 D.L ℝ * φ = q • aux_sym_9261 H.L ℝ
theorem aux_eq_lem_11993 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace aux_sym_9407
variable (h : aux_sym_9407 H D φ z q)
include h
theorem aux_sym_364 (x : aux_sym_3583 H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [aux_eq_lem_10312, mulVec_mulVec, h.aux_sym_7755, zero_mulVec, neg_zero]
theorem aux_sym_2692 (y : aux_sym_3583 H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [aux_sym_5935, Matrix.add_mul, h.hom, h.aux_sym_7755, add_zero]
theorem complex_eq_zero_lem_24 (Z : aux_sym_3583 H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ aux_sym_135 z = 0 := by
  obtain ⟨u, v, rfl⟩ := aux_sym_9828 Z
  have r : ∀ x, ad D.L ℂ (aux_sym_135 (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (aux_sym_135 x) ∧ ad D.L ℂ (aux_sym_135 (φ *ᵥ x)) *ᵥ aux_sym_135 z = 0 :=
    fun x => ⟨by rw [complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_11993, ← aux_eq_lem_11993, h.hom], by rw [complex_eq_lem_106, ← eq_of_matrix_lem_759, h.aux_sym_364, aux_lem_28124, map_zero]⟩
  rw [mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨aux_eq_lem_3490 (r u).1 (aux_eq_lem_2081 I (r v).1), by simp⟩
theorem aux_sym_905 (y : aux_sym_3583 H.n ℝ) : D.aux_sym_905 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.aux_sym_905 y := by
  rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_11993, ← aux_eq_lem_11993, h.aux_sym_2692]
theorem complex_eq_lem_645 (y : aux_sym_3583 H.n ℝ) : D.aux_sym_905 (φ *ᵥ y + z) *ᵥ aux_sym_135 z = (0 : ℂ) • aux_sym_135 z := by
  rw [aux_eq_lem_7300, aux_sym_5935, add_mulVec, h.aux_sym_364, aux_sym_6513, add_zero, aux_lem_28124, map_zero, zero_smul]
theorem pm (y : aux_sym_3583 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  aux_eq_lem_2081 _ (aux_eq_lem_11273 (aux_eq_lem_2081 I (h.aux_sym_905 y)) (aux_eq_lem_6751 (h.aux_sym_905 y)))
theorem aux_sym_68 (y : aux_sym_3583 H.n ℝ) : D.aux_sym_68 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.aux_sym_68 y := by
  rw [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_68, ← neg_smul, ← neg_smul]
  exact aux_eq_lem_2081 _ (aux_eq_lem_3490 (aux_eq_lem_2081 I (h.aux_sym_905 y)) (aux_eq_lem_6751 (h.aux_sym_905 y)))
theorem e2 (Z : aux_sym_3583 H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  aux_eq_lem_3490 (aux_eq_lem_3490 aux_eq_lem_14783 (h.complex_eq_zero_lem_24 Z).1) (aux_eq_lem_2081 _ (aux_eq_lem_6751 (h.complex_eq_zero_lem_24 Z).1))
omit h in
theorem aux_eq_lem_9298 (y : aux_sym_3583 H.n ℝ) : aux_sym_135 (φ *ᵥ y + z) = φ.map ofReal *ᵥ aux_sym_135 y + aux_sym_135 z := by rw [← eq_of_matrix_lem_759, aux_lem_28124, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := aux_lem_28311 (aux_eq_lem_3490 (aux_lem_7356 (h.pm x) (h.pm y)) (aux_lem_7356 (aux_eq_lem_11273 aux_eq_lem_14783 (h.pm x)) (aux_eq_lem_11273 aux_eq_lem_14783 (h.pm y))))
    (((aux_lem_6194 D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((aux_lem_6194 H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [AuxStruct54.co, AuxStruct54.co, aux_eq_lem_9298, mulVec_add, (eq_of_complex_lem_859 (h.complex_eq_lem_645 x)).1, aux_sym_6373 (h.pm x), mulVec_smul, ← aux_sym_6373 k]
  simp
theorem aux_lem_1688 : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem aux_sym_79 {g : aux_sym_5046 D.n ℂ} {g' : aux_sym_5046 H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ aux_sym_135 z = aux_sym_135 z) (hy : y ∈ H.X) :
    complexDef_122 D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ complexDef_122 H g' x y := by
  rw [complexDef_122, complexDef_122, aux_eq_lem_9298, aux_eq_lem_9298, mulVec_add, f, add_sub_add_right_eq_sub, aux_sym_6373 e, ← mulVec_sub, aux_sym_6373 (h.aux_sym_68 y), h.aux_lem_1688.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem complex_eq_lem_349 (y : aux_sym_3583 H.n ℝ) (Z : aux_sym_3583 H.n ℂ) : aux_sym_135 (φ *ᵥ y + z) ⬝ᵥ aux_sym_6671.aux_sym_9261 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (aux_sym_135 y ⬝ᵥ aux_sym_6671.aux_sym_9261 H.L ℂ *ᵥ Z) := by
  have k : aux_sym_135 z ⬝ᵥ aux_sym_6671.aux_sym_9261 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    aux_sym_3853 ((dotProductBilin ℂ ℂ (aux_sym_135 z)).comp ((aux_sym_6671.aux_sym_9261 D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change aux_sym_135 z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← aux_sym_6373 (h.complex_eq_zero_lem_24 u).1, ← neg_eq_zero, ← aux_eq_lem_8861, (h.complex_eq_zero_lem_24 u).2, zero_dotProduct]) Z
  rw [aux_eq_lem_9298, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, complex_eq_lem_278, complex_eq_lem_278,
    ← transpose_map, ← aux_eq_lem_11993, ← aux_eq_lem_11993, h.aux_sym_9261, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem aux_sym_5811 (k : aux_sym_8323) {f : aux_sym_3583 D.n ℝ → ℂ} (a : D.aux_sym_8435 f) : H.aux_sym_8435 fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ aux_sym_4150)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co aux_sym_4150 hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co aux_sym_4150 hx))⟩
theorem aux_sym_4913 (k : aux_sym_8323) {f : aux_sym_3583 D.n ℝ → ℂ} (a : f ∈ D.aux_sym_4913) : (fun y => f (φ *ᵥ y + z)) ∈ H.aux_sym_4913 := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.aux_sym_5811 k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem aux_sym_8370 : aux_sym_9407 H (aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)) φ z q := ⟨h.hom, h.aux_sym_7755, fun y hy => (aux_sym_10665.P.aux_eq_lem_1843 _).ge (h.mem y hy), h.inj, h.aux_sym_9261⟩

variable (cn : auxDef_10560) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (aux_sym_1303 : b * q = a)
include cn bs aux_sym_1303
theorem aux_decl_104 {G : ℝ → aux_sym_5046 D.n ℂ} {G' : ℝ → aux_sym_5046 H.n ℂ} {Z : aux_sym_3583 H.n ℂ} (d : aux_sym_4569 G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : aux_sym_4569 G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, AuxNs120 D (G t) ∧ AuxNs120 H (G' t) ∧ ∃ y, complexDef_122 H (G' t) x y ∧
      complexDef_122 D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.aux_sym_9256 (G 1) (φ *ᵥ x + z) ^ b = H.aux_sym_9256 (G' 1) x ^ a := by
  have := aux_sym_2745 (ψ := fun t => D.aux_sym_9256 (G t) (φ *ᵥ x + z) ^ b / H.aux_sym_9256 (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.aux_sym_9256 (G t) (φ *ᵥ y + z) ^ b / H.aux_sym_9256 (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := aux_sym_10665.P.aux_eq_lem_13875 cn r'.1
    convert ((complex_deriv_lem_113 r.1 d).fun_pow b).fun_div ((complex_deriv_lem_113 r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co aux_sym_4150 r'.1]; exact h.e2 _
    rw [aux_sym_6373 (aux_lem_28311 k (aux_sym_10665.P.aux_sym_7565 aux_lem_6194 aux_lem_11768 r.1).1.1 (aux_sym_10665.P.aux_sym_7565 aux_lem_6194 aux_lem_11768 r'.1).1.1), bs, h.complex_eq_lem_349, d.1, d'.1, e,
      aux_sym_10665.P.aux_eq_lem_13875 cn r.1, show (a : ℂ) = b * q by exact_mod_cast aux_sym_1303.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, aux_sym_10665.P.aux_eq_lem_13875 cn hx, aux_sym_10665.P.aux_eq_lem_13875 cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end aux_sym_9407
end aux_sym_6671.aux_sym_6529.aux_sym_6270
