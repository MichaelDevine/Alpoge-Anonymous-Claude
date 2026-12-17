import Proofs.Matrix.MatrixDetComplex32
import Proofs.Matrix.MatrixDetTraceEq43
import Proofs.Integration.IntegralMatrixDetMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.MatrixDetNs5
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 aux_sym_2281.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def aux_sym_5904 (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def aux_sym_9621 (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem aux_sym_5904.const (C : Matrix κ κ ℂ) : aux_sym_5904 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem aux_sym_9621.const (C : κ → ℂ) : aux_sym_9621 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem aux_sym_5904.add (h : aux_sym_5904 𝓡 A) (k : aux_sym_5904 𝓡 B) : aux_sym_5904 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem aux_sym_5904.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : aux_sym_5904 𝓡 A) : aux_sym_5904 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem aux_sym_9621.smul (c : ℂ) (h : aux_sym_9621 𝓡 v) : aux_sym_9621 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem aux_sym_9621.aux_sym_191 (h : aux_sym_9621 𝓡 v) : aux_sym_9621 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem aux_sym_5904.aux_sym_79 (h : aux_sym_5904 𝓡 A) : aux_sym_5904 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem aux_sym_5776 [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem aux_sym_5904.mul [Fintype κ] (h : aux_sym_5904 𝓡 A) (k : aux_sym_5904 𝓡 B) : aux_sym_5904 𝓡 fun x => A x * B x := fun i j => aux_sym_5776 (h i) fun l => k l j
theorem aux_sym_5904.aux_sym_192 [Fintype κ] (h : aux_sym_5904 𝓡 A) (k : aux_sym_9621 𝓡 v) : aux_sym_9621 𝓡 fun x => A x *ᵥ v x := fun i => aux_sym_5776 (h i) k
theorem aux_sym_9621.aux_decl_322 [Fintype ι] {c : X → ι → ℂ} (h : aux_sym_9621 𝓡 c) (ξ : ι → κ → ℂ) : aux_sym_9621 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact aux_sym_5776 h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem aux_sym_9621.ad {D : AuxStruct54} {v : X → aux_sym_3583 D.n ℂ} (h : aux_sym_9621 𝓡 v) : aux_sym_5904 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [aux_sym_6671.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact aux_sym_5776 h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem aux_sym_9621.e2 {D : AuxStruct54} {v : X → aux_sym_3583 D.n ℂ} (h : aux_sym_9621 𝓡 v) : aux_sym_5904 𝓡 fun x => D.e2 (v x) := by
  simp only [AuxStruct54.e2, pow_two]
  exact ((aux_sym_5904.const 1).add h.ad).add (aux_sym_5904.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def subalgebraComplexAnalyticDef_2 (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem complex_analytic_iff_lem_4 {x : E} {v : E → κ → ℂ} : aux_sym_9621 (subalgebraComplexAnalyticDef_2 x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem aux_sym_5904.aux_sym_5420 {x : E} {A : E → κ → κ → ℂ} (h : aux_sym_5904 (subalgebraComplexAnalyticDef_2 x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => complex_analytic_iff_lem_4.1 (h i)
theorem aux_decl_204 {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def aux_sym_7848 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def aux_decl_331 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem aux_eq_zero_lem_471 (h : X * A = -I • X) : X * aux_sym_7848 A = X ∧ X * aux_decl_331 A = 0 := by
  have := I_mul_I
  simp only [aux_sym_7848, aux_decl_331, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem aux_eq_lem_2499 (h : X * A = I • X) : X * aux_decl_331 A = X := by
  have := I_mul_I
  simp only [aux_decl_331, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem aux_eq_lem_16417 (h : A *ᵥ v = I • v) : aux_decl_331 A *ᵥ v = v := by
  have := I_mul_I
  simp only [aux_decl_331, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem aux_eq_zero_lem_293 (h : A *ᵥ v = 0) : aux_sym_7848 A *ᵥ v = 0 := by
  simp only [aux_sym_7848, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem aux_eq_lem_13651 (h : A * X = X * E) : aux_sym_7848 A * X = X * aux_sym_7848 E := by
  simp only [aux_sym_7848, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem aux_lem_975 (A : Matrix κ κ ℂ) : I • (aux_decl_331 A - aux_sym_7848 A) = A := by
  have := I_mul_I
  rw [aux_decl_331, aux_sym_7848]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem aux_eq_lem_11842 : aux_sym_7848 A * A = -I • aux_sym_7848 A := by
  have := I_mul_I
  rw [aux_sym_7848, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem aux_eq_lem_2783 : aux_decl_331 A * A = I • aux_decl_331 A := by
  have := I_mul_I
  rw [aux_decl_331, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem aux_eq_lem_10830 : aux_sym_7848 A * aux_sym_7848 A = aux_sym_7848 A := (aux_eq_zero_lem_471 (aux_eq_lem_11842 h)).1
theorem aux_decl_178 (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem aux_eq_zero_lem_2068 (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem aux_eq_lem_7965 (e : aux_sym_7848 A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← aux_eq_lem_13651 rfl, aux_eq_lem_11842 h, smul_mulVec]
omit h
theorem aux_sym_9757 {aux_sym_5514 h_step_24671 aux_sym_8586 aux_sym_4644 C : Matrix κ κ ℂ} (h1 : h_step_24671 * aux_sym_4644 = h_step_24671) (h2 : aux_sym_4644 * h_step_24671 = aux_sym_4644) (h3 : aux_sym_8586 * aux_sym_5514 = aux_sym_5514) (h4 : aux_sym_5514 * aux_sym_8586 = aux_sym_8586)
    (a : aux_sym_4644 * aux_sym_8586 = 0) (b : aux_sym_8586 * aux_sym_8586 = aux_sym_8586) (c : aux_sym_4644 * aux_sym_4644 = aux_sym_4644)
    (e : C = (aux_sym_8586 - aux_sym_4644) * (aux_sym_5514 - h_step_24671) - (aux_sym_5514 - h_step_24671) * (aux_sym_8586 - aux_sym_4644) - (aux_sym_5514 - h_step_24671) + (aux_sym_8586 - aux_sym_4644)) :
    (aux_sym_8586 - aux_sym_4644) * C - C * (aux_sym_8586 - aux_sym_4644) = C + C := by
  have e1 : aux_sym_4644 * aux_sym_5514 = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : h_step_24671 * aux_sym_8586 = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = aux_sym_5514 * aux_sym_4644 - aux_sym_8586 * h_step_24671 := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * aux_sym_4644 - b * h_step_24671 - e1 * aux_sym_4644 + a * h_step_24671 - aux_sym_5514 * a + aux_sym_8586 * e2 + aux_sym_5514 * c - aux_sym_8586 * h1
theorem eq_of_det_lem_39 (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem aux_eq_lem_3120 (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : AuxStruct54} {a b : aux_sym_3583 D.n ℂ}
theorem aux_lem_15939 : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem aux_injective_lem_139 {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (aux_sym_5248 D.L R)).2 fun _ => aux_eq_zero_lem_300 D.mem
theorem aux_sym_6513 {R : Type} [Field R] [CharZero R] (x : aux_sym_3583 D.n R) : ad D.L R x *ᵥ x = 0 :=
  aux_eq_zero_lem_300 D.mem (by rw [aux_eq_lem_5927, sub_self])
theorem complex_eq_lem_401 (a : aux_sym_3583 D.n ℂ) : (aux_sym_7848 (ad D.L ℂ a))ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * aux_decl_331 (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 a)
  rw [show (aux_sym_7848 (ad D.L ℂ a))ᵀ = aux_sym_7848 (ad D.L ℂ a)ᵀ by simp only [aux_sym_7848, transpose_smul, transpose_sub, transpose_pow], aux_eq_lem_13651 t,
    aux_sym_7848, aux_decl_331, neg_sq]
  congr 1
  module

theorem aux_sym_4638 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : aux_sym_7848 (ad D.L ℂ a) * aux_sym_7848 (ad D.L ℂ b) = aux_sym_7848 (ad D.L ℂ a))
    (h2 : aux_sym_7848 (ad D.L ℂ b) * aux_sym_7848 (ad D.L ℂ a) = aux_sym_7848 (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, aux_sym_7848 (ad D.L ℂ a) * aux_sym_7848 (ad D.L ℂ b) = aux_sym_7848 (ad D.L ℂ a) → aux_decl_331 (ad D.L ℂ b) * aux_decl_331 (ad D.L ℂ a) = aux_decl_331 (ad D.L ℂ a) :=
    fun h => eq_of_det_lem_39 (det_ne_zero_lem_7 D.mem) (by rw [← mul_assoc, ← complex_eq_lem_401, mul_assoc, ← complex_eq_lem_401, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (aux_eq_zero_lem_2068 hb (aux_injective_lem_139 ?_) aux_lem_15939.1)
  have e := aux_sym_9757 h1 h2 (t h1) (t h2) (aux_eq_zero_lem_471 (aux_eq_lem_11842 hb)).2 (aux_eq_lem_2499 (aux_eq_lem_2783 hb)) (aux_eq_lem_10830 hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [aux_eq_lem_15803 (_ - _), map_sub, map_smul, ← aux_eq_lem_15803 (_ *ᵥ _), aux_eq_lem_5927, aux_eq_lem_15803 (_ - _), map_sub, ← aux_eq_lem_15803, ← aux_eq_lem_15803]
      have aux_sym_10896 := aux_lem_975 (ad D.L ℂ a)
      have aux_sym_8738 := aux_lem_975 (ad D.L ℂ b)
      generalize aux_decl_331 (ad D.L ℂ a) - aux_sym_7848 (ad D.L ℂ a) = S at *
      generalize aux_decl_331 (ad D.L ℂ b) - aux_sym_7848 (ad D.L ℂ b) = T at *
      rw [← aux_sym_10896, ← aux_sym_8738]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [aux_eq_lem_5927, aux_eq_lem_15803 (_ • _), map_smul, ← aux_eq_lem_15803]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← aux_lem_975 (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem complex_eq_lem_651 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : aux_sym_7848 (ad D.L ℂ b) *ᵥ a = 0) :
    aux_sym_7848 (ad D.L ℂ b) * ad D.L ℂ a * aux_sym_7848 (ad D.L ℂ b) = aux_sym_7848 (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [aux_sym_7848, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (aux_sym_5248 D.L ℂ) h
  rw [map_smul, ← aux_eq_lem_15803, ← aux_eq_lem_15803, aux_eq_lem_5927 b (_ *ᵥ _)] at e
  have k := aux_decl_178 hb (X := aux_sym_7848 (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, aux_eq_lem_11842 hb, smul_mul_assoc, mul_smul_comm]
    module) aux_lem_15939.2
  rw [aux_eq_lem_5927, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, aux_eq_lem_11842 hb, smul_mul_assoc] at k
  exact (aux_eq_zero_lem_471 k.symm).1

theorem complex_eq_zero_lem_38 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : aux_sym_7848 (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * aux_sym_7848 (ad D.L ℂ b) = 0 := by
  have e := congrArg (aux_sym_5248 D.L ℂ) (aux_eq_lem_7965 hb h)
  rw [map_smul, ← aux_eq_lem_15803, ← aux_eq_lem_15803, aux_eq_lem_5927] at e
  refine aux_lem_10768 fun _ v => congrArg _ ((aux_eq_zero_lem_2068 hb ?_ aux_lem_15939.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← aux_eq_lem_13651 rfl, aux_eq_lem_11842 hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem aux_eq_lem_5369 (y : aux_sym_3583 D.n ℝ) : D.aux_sym_905 y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [aux_sym_905, aux_sym_135, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem aux_lem_8533 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_sym_8728 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (aux_sym_135 y) ^ 3 = -ad D.L ℂ (aux_sym_135 y) := by
  have := congrArg ofRealHom.mapMatrix (aux_lem_8533 h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (aux_eq_lem_5369 y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : aux_sym_5046 D.n R}
theorem aux_lem_2885 : AuxNs120 D (1 : aux_sym_5046 D.n R) := ⟨by simp, fun x => by simp⟩
theorem aux_sym_2164 (h : AuxNs120 D g) (k : AuxNs120 D g') : AuxNs120 D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem aux_lem_273 (h : AuxNs120 D g) (i : g * g' = 1) : AuxNs120 D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem aux_eq_lem_10492 (h : AuxNs120 D g) : gᵀ * aux_sym_9261 D.L R * g = aux_sym_9261 D.L R := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem aux_lem_778 {x : aux_sym_3583 D.n ℝ} (h : x ∈ D.X) : complexDef_122 D 1 x x := ⟨h, by simp⟩

theorem aux_lem_20500 {y₀ y₁ : aux_sym_3583 D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : aux_sym_5046 D.n ℂ} (u : AuxNs120 D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ aux_sym_135 y₀ = 0) :
    complexDef_122 D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := complex_eq_lem_651 (aux_sym_8728 h₁) e
  have q : _ = k * D.pm y₀ := aux_eq_lem_13651 (u.2 (aux_sym_135 y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := aux_eq_lem_10830 (aux_sym_8728 h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := aux_eq_lem_10830 (aux_sym_8728 h₁)
  have g1 : D.pm y₁ * aux_sym_7848 (ad D.L ℂ (k *ᵥ aux_sym_135 y₀)) * D.pm y₁ = D.pm y₁ * aux_sym_7848 (ad D.L ℂ (k *ᵥ aux_sym_135 y₀)) := by
    generalize ad D.L ℂ (k *ᵥ aux_sym_135 y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [aux_sym_7848, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices aux_sym_7848 (ad D.L ℂ (k *ᵥ aux_sym_135 y₀)) * D.pm y₁ = aux_sym_7848 (ad D.L ℂ (k *ᵥ aux_sym_135 y₀)) ∧
      D.pm y₁ * aux_sym_7848 (ad D.L ℂ (k *ᵥ aux_sym_135 y₀)) = D.pm y₁ from ⟨h₁, aux_eq_lem_16417 (aux_sym_4638 (aux_sym_8728 h₁) this.1 this.2)⟩
  generalize aux_sym_7848 (ad D.L ℂ (k *ᵥ aux_sym_135 y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := eq_of_det_lem_39 d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', aux_eq_lem_3120 d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end aux_sym_6671.N.MatrixDetNs5
