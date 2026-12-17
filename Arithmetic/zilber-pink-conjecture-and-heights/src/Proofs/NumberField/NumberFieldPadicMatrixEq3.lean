import Proofs.NumberField.NumberFieldMatrixDet60
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_8460
open Matrix NumberField
open L (aux_sym_10576 aux_eq_lem_10312 trace_eq_lem_82 aux_eq_lem_351 aux_eq_lem_13520 aux_eq_lem_14178)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem aux_eq_lem_4159 [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem of_matrix_lem_197 [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem eq_of_matrix_lem_783 [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem aux_sym_6299 (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem matrix_eq_lem_144 [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem aux_sym_5776 (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem trace_of_matrix_lem [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem aux_eq_lem_10227 (x : aux_sym_3583 n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem of_ring_hom_lem [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : aux_sym_3583 n K} {i j : ℤ}
theorem aux_iff_lem_1556 : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem aux_mem_lem_1498 (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem aux_lem_99 (V : Submodule K (aux_sym_3583 n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem mem_of_submodule_lem_96 {c : ℕ} (z : aux_sym_9732 L c h) (V : Submodule K (aux_sym_3583 n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : aux_sym_3583 n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem aux_lem_13674 {h₁ : aux_sym_3583 m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := aux_lem_99 ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => aux_mem_lem_1498 l (aux_iff_lem_1556.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, aux_iff_lem_1556.1 b, mulVec_smul]))) a
theorem mem_of_ring_hom_lem_31 (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (aux_sym_3583 n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine aux_lem_99 V (fun j l y b => aux_mem_lem_1498 l (aux_iff_lem_1556.2 ?_)) a
  rw [← aux_eq_lem_10227, ← eq_of_matrix_lem_783, aux_iff_lem_1556.1 b]; exact funext fun k => by simp
theorem aux_eq_lem_1350 {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) (a : aux_sym_3583 n K) : ad L K (z *ᵥ a) = z * ad L K a := aux_eq_lem_4159 fun y => by
  rw [aux_eq_lem_10312, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 a, mulVec_neg]
theorem aux_lem_18597 (σ : K ≃+* K) {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) : z.map σ ∈ aux_sym_5619 L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← aux_eq_lem_10227, ← of_matrix_lem_197, ← of_matrix_lem_197, hz]
theorem spec {c : ℕ} (z : aux_sym_9732 L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (mem_of_submodule_lem_96 z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, aux_iff_lem_1556.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure aux_sym_3377 (L : MatrixSumStruct n) (L₁ : MatrixSumStruct m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : aux_sym_5046 n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ aux_sym_5619 L₁ K
  e : ε ∈ aux_sym_5619 L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : aux_sym_5046 n K} (p : aux_sym_3377 L L₁ J J' ε)
include p
theorem aux_sym_3377.aux_eq_lem_959 (y : aux_sym_3583 m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, aux_eq_lem_1350 p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem aux_sym_3377.aux_eq_lem_15149 (y : aux_sym_3583 m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, aux_eq_lem_1350 p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem aux_sym_3377.aux_sym_9261 : Jᵀ * aux_sym_9261 L₁ K = aux_sym_9261 L K * J' := aux_eq_lem_4159 fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * aux_sym_6671.aux_sym_9261 L₁ K) *ᵥ y = a ⬝ᵥ (aux_sym_6671.aux_sym_9261 L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, p.f, Matrix.mul_assoc, p.aux_eq_lem_15149,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← aux_eq_lem_1350 p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem aux_sym_3377.map (σ : K ≃+* K) : aux_sym_3377 L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← of_matrix_lem_197, p.a], by rw [← of_matrix_lem_197, p.b], by rw [← of_matrix_lem_197, p.c], of_matrix_lem_197 σ J J' ▸ aux_lem_18597 σ p.d, aux_lem_18597 σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← eq_of_matrix_lem_783, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← of_matrix_lem_197, ← of_matrix_lem_197, p.f]⟩
omit p

variable {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {a : aux_sym_3583 n K} (k : Fin R.m)
theorem aux_eq_lem_3924 (y : aux_sym_3583 n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem eq_of_matrix_lem_323 {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  aux_eq_lem_4159 fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := aux_eq_lem_3924 R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem aux_eq_lem_2685 (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := aux_eq_lem_4159 fun y => by
  obtain ⟨c, e⟩ := aux_eq_lem_3924 R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.aux_sym_7358 a m).2 k).1, smul_comm]
theorem aux_eq_lem_708 (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := eq_of_matrix_lem_323 R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.aux_sym_7358 a m).1 b q, (R.aux_sym_3763 k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.aux_sym_7358 a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.aux_sym_3763 j).2.2.1 k e, smul_zero, smul_zero]]
theorem aux_eq_lem_267 : R.π k * R.π k = R.π k := aux_eq_lem_4159 fun y => by
  obtain ⟨c, e⟩ := aux_eq_lem_3924 R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.aux_sym_3763 k).2.1]
theorem sum_mem_lem_39 (y : aux_sym_3583 n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem sum_eq_lem_207 (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.aux_sym_3763 k).2.2.2 a m, sub_zero]
theorem sum_eq_zero_lem_30 : (1 - ∑ k, R.π k) * R.π k = 0 := aux_eq_lem_4159 fun y => by
  obtain ⟨c, e⟩ := aux_eq_lem_3924 R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.aux_sym_3763 k).2.2.1 j q) (by simp), (R.aux_sym_3763 k).2.1, sub_self, smul_zero, zero_mulVec]
theorem aux_eq_zero_lem_968 (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (aux_eq_lem_708 R k m)
  simp only [← mulVec_mulVec, aux_iff_lem_1556.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem aux_lem_17504 {c : ℕ} (m : a ∈ T) (z : aux_sym_9732 L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.aux_sym_3763 k).1 ((R.aux_sym_3763 k).2.1.symm.trans (mem_of_submodule_lem_96 z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => aux_eq_zero_lem_968 R k m b (e j)) _))
theorem aux_eq_lem_14943 : R.aux_sym_6568 (R.aux_sym_6568 k) = k := R.inj _ _ fun a m => by rw [((R.aux_sym_7358 a m).2 (R.aux_sym_6568 k)).2, ((R.aux_sym_7358 a m).2 k).2, neg_neg]
variable [CharZero K]
theorem aux_eq_zero_lem_1057 (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  aux_lem_99 (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => aux_eq_zero_lem_968 R k m b fun e => (R.aux_sym_3763 k).1 ((R.aux_sym_3763 k).2.1.symm.trans
    (aux_lem_99 (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => aux_eq_zero_lem_968 R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem aux_decl_178 {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine eq_of_matrix_lem_323 R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.aux_sym_7358 _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.aux_sym_3763 k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.aux_sym_3763 k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.aux_sym_7358 a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.aux_sym_3763 j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem aux_eq_lem_404 : (R.π (R.aux_sym_6568 k))ᵀ * aux_sym_9261 L K = aux_sym_9261 L K * R.π k := by
  have p : ∀ k, (R.π (R.aux_sym_6568 k))ᵀ * aux_sym_9261 L K = (R.π (R.aux_sym_6568 k))ᵀ * aux_sym_9261 L K * R.π k := fun k => aux_decl_178 R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (aux_sym_9261 L K * _), ← aux_eq_lem_351, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, aux_eq_lem_2685 R _ m,
      ((R.aux_sym_7358 a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.aux_sym_6568 k))
  simp only [aux_eq_lem_14943, transpose_mul, transpose_transpose, aux_eq_lem_13520] at this
  rw [this, p k, Matrix.mul_assoc]
theorem aux_eq_lem_6404 (z : ε ∈ aux_sym_5619 L K) : R.π k * ε * R.π k = R.π k * ε := (aux_decl_178 R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, aux_eq_lem_708 R k m, smul_mul_assoc]).symm
include R in
theorem aux_mem_lem_1712 (z : ε ∈ aux_sym_5619 L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← aux_eq_lem_6404 R k z, ← mulVec_mulVec, (R.aux_sym_3763 k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem aux_sym_5843 {x : ι → K} (a : AuxNs34 v r x) (l : r ≤ s) : AuxNs34 v s x := fun i => (a i).trans l
theorem aux_lem_9735 {A : Matrix ι κ K} (a : aux_sym_8736 v r A) (l : r ≤ s) : aux_sym_8736 v s A := fun i j => (a i j).trans l
theorem aux_lem_18774 {x y : ι → K} (a : AuxNs34 v r x) (b : AuxNs34 v r y) : AuxNs34 v r (x - y) := by
  rw [sub_eq_add_neg]; exact AuxNs34.add a fun i => by simpa using b i
theorem sum_lem_36 [Fintype ι] {π : ι → aux_sym_5046 n K} (l : 1 ≤ r) (a : ∀ i, aux_sym_8736 v r (π i)) : aux_sym_8736 v r (1 - ∑ i, π i) := fun i =>
  aux_lem_18774 (aux_lem_9735 aux_lem_25994 l i) fun j => by
    rw [Matrix.sum_apply]; exact aux_le_lem_93 _ (one_pos.le.trans l) fun k _ => a k i j
theorem aux_lem_8010 {A : aux_sym_5046 n K} (a : aux_sym_8736 v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := aux_le_lem_93 _ l fun i _ => a i i
end
theorem aux_sym_2804 (l : aux_sym_7730) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem aux_decl_269 (l : aux_sym_7730) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) (σ : ℂ ≃+* ℂ)
theorem aux_lem_13091 (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem of_matrix_lem_305 {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : aux_sym_8736 (aux_sym_10744 l) r A) : aux_sym_8736 v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem aux_eq_lem_2129 {n : ℕ} (g : aux_sym_5566 n) : (aux_sym_8265 l g).1.map v.κ = aux_sym_9701 g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem eq_of_matrix_lem_109 (A : Matrix ι κ ℚ) : (aux_sym_9701 A).map σ = aux_sym_9701 A := Matrix.ext fun i j => map_ratCast σ _
theorem eq_of_matrix_complex_lem_277 {F : AuxStruct297} {A : Matrix ι κ ℂ} (a : matrixComplexDef_135 F A) (e : aux_sym_9214 F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem of_matrix_complex_lem_83 (aux_sym_1194 : auxDef_3310) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : AuxNs5577 q A) (d : q ∣ q₁) (p : 0 < q₁) :
    aux_sym_8736 w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (aux_sym_1194 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem aux_lem_7480 {n : ℕ} {U : aux_sym_5898 n} {a : aux_sym_3583 n ℂ} (h : a ∈ aux_sym_13 U) : σ ∘ a ∈ aux_sym_13 U :=
  L.aux_lem_3956.2 fun φ => L.aux_lem_3956.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem of_complex_lem_236 {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) (z : ε ∈ aux_sym_5619 D.L ℂ) : aux_sym_3377 D.L D₁.L b.J b.J' ε :=
  ⟨b.aux_sym_4775.1, b.aux_sym_4775.2.1, b.aux_sym_4775.2.2.1, b.aux_sym_4775.2.2.2.2.1, z, b.aux_sym_4775.2.2.2.2.2.2⟩
theorem sum_eq_lem_886 {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {δ : aux_sym_5046 D.n ℚ} {R : AuxNs2394 D.L (aux_sym_13 𝔱)} {F : AuxStruct297} {q : ℕ} (r : aux_sym_9152 x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := aux_eq_lem_4159 fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← eq_of_matrix_lem_783, sum_eq_lem_207 R (aux_lem_7480 σ (sum_mem_lem_39 R _))]
  rw [← this, aux_sym_6299, matrix_eq_lem_144, aux_sym_5776, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, sum_eq_zero_lem_30]
end aux_sym_6671.aux_sym_6929.aux_sym_8460
