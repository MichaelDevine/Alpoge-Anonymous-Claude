import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.Matrix.MatrixDetTraceEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]

theorem aux_sym_7816 (i : Fin n) : ad H.L R (Pi.single i 1) = (H.L.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem aux_eq_lem_13733 (y : aux_sym_3583 n R) : ad H.L R y = ∑ i, y i • ad H.L R (Pi.single i 1) := by simp only [aux_sym_7816]; rfl
theorem aux_lem_1673 {g : aux_sym_5046 n R} (h : ∀ i, g * ad H.L R (Pi.single i 1) = ad H.L R (g *ᵥ Pi.single i 1) * g) : aux_sym_10576 H.L g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, sum_eq_of_finset_lem_161, Finset.sum_mul]
  rw [aux_eq_lem_13733, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, aux_sym_8511, mul_smul_comm, smul_mul_assoc, h]
variable (H R) in
structure AuxStruct77 : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  aux_sym_9261 : IsUnit (aux_sym_9261 H.L R).det
  aux_sym_8728 : ∀ i, H.wt i ≠ 0 → ad H.L R (Pi.single i 1) ^ 3 = 0
theorem AuxStruct77.inj (γ : AuxStruct77 H R) {y : aux_sym_3583 n R} (h : ad H.L R y = 0) : y = 0 :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) (funext fun i => by
    rw [mulVec_zero, ← single_one_dotProduct i (_ *ᵥ _), trace_eq_lem_82, h, mul_zero, trace_zero]; rfl)
theorem AuxStruct77.aux_decl_300 (γ : AuxStruct77 H R) {δ : aux_sym_5046 n R} (d : ∀ i, ad H.L R (δ *ᵥ Pi.single i 1) = δ * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * δ) :
    ∃ y, δ = ad H.L R y := by
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) fun j => (ad H.L R (Pi.single j 1) * δ).trace
  have h1 : ∀ w, (ad H.L R w * (δ - ad H.L R y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← trace_eq_lem_82, hy, aux_eq_lem_13733, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  refine ⟨y, sub_eq_zero.1 (Matrix.ext fun a i => ?_)⟩
  have : (δ - ad H.L R y) *ᵥ Pi.single i 1 = 0 :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) (funext fun j => by
      have := h1 (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [aux_eq_lem_5927, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← trace_sub, ← mul_sub] at this
      rw [mulVec_zero, ← single_one_dotProduct j (_ *ᵥ _), trace_eq_lem_82, sub_mulVec, aux_sym_6328, d, aux_eq_lem_5927, Pi.zero_apply, ← this]
      congr 2; noncomm_ring)
  simpa using congrFun this a

theorem AuxStruct77.aux_sym_9418 (γ : AuxStruct77 H R) {i} (hi : H.wt i ≠ 0) (a b : R) : x H i a * x H i b = x H i (a + b) := by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.aux_sym_8728 i hi
  have aux_sym_10046 : ad H.L R (Pi.single i 1) ^ 4 = 0 := by rw [pow_succ, c, zero_mul]
  simp only [x, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← pow_two, ← pow_succ, ← pow_succ', ← pow_mul]
  norm_num only
  rw [c, aux_sym_10046]
  match_scalars <;> first | ring1 | linear_combination (-a * b) * h
theorem aux_eq_lem_213 (i) : x H i (0 : R) = 1 := by simp [x]
theorem AuxStruct77.aux_lem_11690 (γ : AuxStruct77 H R) {i} (hi : H.wt i ≠ 0) (a : R) : aux_sym_10576 H.L (x H i a) := fun y => by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.aux_sym_8728 i hi
  have c1 := congrArg (fun M => ad H.L R (M *ᵥ y)) c
  simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, aux_eq_lem_5927, zero_mulVec, aux_eq_zero_lem_1359] at c c1
  simp only [x, add_mulVec, smul_mulVec, one_mulVec, pow_two (ad H.L R (Pi.single i 1)), ← mulVec_mulVec, aux_sym_5935, aux_sym_8511, aux_eq_lem_5927]
  generalize ad H.L R (Pi.single i 1) = D at *
  generalize ad H.L R y = Y at *
  have c0 : ∀ M, D * (D * (D * M)) = 0 := fun M => by rw [← mul_assoc, ← mul_assoc, c, zero_mul]
  rw [mul_assoc] at c
  have c2 : D * (D * (Y * D)) = D * (Y * (D * D)) := γ.three.smul_left_cancel.1 (by
    simp only [mul_sub, sub_mul, mul_assoc, c, c0, mul_zero] at c1
    linear_combination (norm := module) -c1)
  have aux_sym_10146 : D * (D * (Y * (D * D))) = 0 := by rw [← c2, c0]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, c, c0, c2, aux_sym_10146,
    mul_zero]
  match_scalars <;> first | ring1 | linear_combination (a ^ 2) * h | linear_combination (-a ^ 2) * h

variable (H R) in
def AuxStruct242 (S : Set (Fin l → ℤ)) : Submodule R (aux_sym_5046 n R) where
  carrier := {M | ∀ i j, H.wt i - H.wt j ∉ S → M i j = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
variable {S S' S'' : Set (Fin l → ℤ)} {M M' g : aux_sym_5046 n R}
theorem aux_sym_449 (h : M ∈ AuxStruct242 H R S) (k : ∀ v ∈ S, v ∈ S') : M ∈ AuxStruct242 H R S' := fun i j a => h i j fun b => a (k _ b)
theorem aux_mem_lem_1909 (h : M ∈ AuxStruct242 H R S) (h' : M' ∈ AuxStruct242 H R S') (k : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : M * M' ∈ AuxStruct242 H R S'' :=
  fun i j a => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun m _ => by
    by_cases b : H.wt i - H.wt m ∈ S
    · rw [h' m j fun c => a (sub_add_sub_cancel (H.wt i) _ _ ▸ k _ b _ c), mul_zero]
    · rw [h i m b, zero_mul]
theorem aux_mem_lem_2560 {i} (h : H.wt i ∈ S) : ad H.L R (Pi.single i 1) ∈ AuxStruct242 H R S := fun a b c => by
  rw [aux_sym_7816, map_apply, show H.L.c i a b = 0 from by_contra fun e => c (by rwa [H.aux_sym_8744 _ _ _ e, add_sub_cancel_right]),
    Int.cast_zero]
theorem aux_sym_3170 {y : aux_sym_3583 n R} (h : ∀ i, H.wt i ∉ S → y i = 0) : ad H.L R y ∈ AuxStruct242 H R S := aux_eq_lem_13733 y ▸ sum_mem fun i _ => by
  by_cases b : H.wt i ∈ S
  · exact Submodule.smul_mem _ _ (aux_mem_lem_2560 b)
  · rw [h i b, zero_smul]; exact zero_mem _
theorem aux_sym_9410 (h : M ∈ AuxStruct242 H R S) (h' : M ∈ AuxStruct242 H R S') (k : ∀ v ∈ S, v ∉ S') : M = 0 := Matrix.ext fun i j =>
  (em _).elim (fun a => h' i j (k _ a)) (h i j)
theorem AuxStruct77.aux_decl_429 (γ : AuxStruct77 H R) {y : aux_sym_3583 n R} (h : ad H.L R y ∈ AuxStruct242 H R S) {i} (hi : H.wt i ∉ S) : y i = 0 := by
  classical
  have := γ.inj (y := y - fun i => if H.wt i ∈ S then y i else 0) (aux_sym_9410 (S := S) (S' := Sᶜ)
    (aux_sym_6328 y _ ▸ sub_mem h (aux_sym_3170 fun i a => if_neg a)) (aux_sym_3170 fun i a => by simp [not_not.1 a]) fun _ => not_not.2)
  simpa [hi] using congrFun this i

def aux_sym_326 (S : Set (Fin l → ℤ)) (ν : Fin l → ℤ) (k : ℕ) : Set (Fin l → ℤ) := {v | v ∈ S ∧ (k : ℤ) < v ⬝ᵥ ν}
variable {ν : Fin l → ℤ} {k : ℕ}
theorem aux_mem_lem_1545 (γ : AuxStruct77 H R) (h : aux_sym_10576 H.L (1 + M)) (hM : M ∈ AuxStruct242 H R (aux_sym_326 S ν k)) :
    ∃ y, ad H.L R y ∈ AuxStruct242 H R (aux_sym_326 S ν k) ∧ M - ad H.L R y ∈ AuxStruct242 H R (aux_sym_326 S ν (k + 1)) := by
  obtain ⟨D, Q, rfl, d0, d1, q⟩ : ∃ D Q, M = D + Q ∧ D ∈ AuxStruct242 H R (aux_sym_326 S ν k) ∧ D ∈ AuxStruct242 H R {v | v ⬝ᵥ ν = k + 1} ∧
      Q ∈ AuxStruct242 H R (aux_sym_326 S ν (k + 1)) :=
    ⟨of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then M i j else 0,
      of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then 0 else M i j, by ext i j; simp only [Matrix.add_apply, of_apply]; split_ifs <;> simp,
      fun i j a => by simp [hM i j a], fun i j a => if_neg a, fun i j a => by
        rw [of_apply]; split_ifs with b
        exacts [rfl, hM i j fun c => a ⟨c.1, by have := c.2; push_cast; omega⟩]⟩
  obtain ⟨y, rfl⟩ := γ.aux_decl_300 (δ := D) fun i => sub_eq_zero.1 (by
    have e := aux_mem_lem_2560 (H := H) (R := R) (S := {H.wt i}) rfl
    have col : ∀ {P : aux_sym_5046 n R} {T : Set (Fin l → ℤ)}, P ∈ AuxStruct242 H R T → ad H.L R (P *ᵥ Pi.single i 1) ∈ AuxStruct242 H R {v | v - H.wt i ∈ T} :=
      fun p => aux_sym_3170 fun j a => by simpa using p j i a
    refine aux_sym_9410 (S := {v | (v - H.wt i) ⬝ᵥ ν = k + 1}) (S' := {v | (k + 1 : ℤ) < (v - H.wt i) ⬝ᵥ ν})
      (sub_mem (col d1) (sub_mem (aux_mem_lem_1909 d1 e ?_) (aux_mem_lem_1909 e d1 ?_))) ?_ fun v a b => (a.symm.trans_gt b).false
    · rintro v a _ rfl; simpa using a
    · rintro _ rfl v a; simpa using a
    have := h (Pi.single i 1)
    rw [show ad H.L R (D *ᵥ Pi.single i 1) - (D * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * D) = Q * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * Q -
        ad H.L R (Q *ᵥ Pi.single i 1) - ad H.L R ((D + Q) *ᵥ Pi.single i 1) * (D + Q) by
      simp only [add_mulVec, one_mulVec, aux_sym_5935, mul_add, add_mul, mul_one, one_mul] at this ⊢
      linear_combination (norm := abel1) -this]
    refine sub_mem (sub_mem (sub_mem (aux_mem_lem_1909 q e ?_) (aux_mem_lem_1909 e q ?_)) (aux_sym_449 (col q) fun v a => a.2)) (aux_mem_lem_1909 (col hM) hM ?_)
    · rintro v a _ rfl; simpa using a.2
    · rintro _ rfl v a; simpa using a.2
    · intro v a w b
      have := a.2; have := b.2
      simp only [Set.mem_setOf_eq, sub_dotProduct, add_dotProduct] at *
      omega)
  exact ⟨y, d0, by rwa [add_sub_cancel_left]⟩

end aux_sym_6671.aux_sym_5566
