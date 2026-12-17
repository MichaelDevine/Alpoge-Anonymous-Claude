import Proofs.Convex.ConvexMatrixDetDefs2
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix aux_sym_6671 aux_sym_6671.L
variable {n : ℕ} {D : aux_sym_2482 n} {L : MatrixSumStruct n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def aux_sym_3042 (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem eq_of_matrix_lem_643 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : aux_sym_3042 R (A * B) = aux_sym_3042 R A * aux_sym_3042 R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem aux_eq_lem_9661 [DecidableEq a] : aux_sym_3042 R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem eq_of_matrix_lem_130 (A : Matrix a b ℚ) : aux_sym_3042 ℚ A = A := rfl
theorem aux_eq_lem_7805 (x : aux_sym_3583 n ℚ) : aux_decl_221 ℚ x = x := rfl
theorem eq_of_ring_hom_lem_161 (f : R →+* R') (A : Matrix a b ℚ) : (aux_sym_3042 R A).map f = aux_sym_3042 R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem eq_of_ring_hom_lem_252 (f : R →+* R') (x : aux_sym_3583 n ℚ) : f ∘ aux_decl_221 R x = aux_decl_221 R' x := funext fun _ => map_ratCast f _
theorem aux_sym_4256 (A : Matrix a (Fin n) ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_3042 R A *ᵥ aux_decl_221 R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem aux_eq_lem_10227 (f : R →+* R') (x : aux_sym_3583 n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_13213 : aux_sym_3042 R (aux_sym_9261 L ℚ) = aux_sym_9261 L R := by ext; simp [aux_sym_3042, aux_sym_9261]
theorem of_linear_map_lem_17 {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem eq_zero_of_linear_map_lem_18 {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem aux_eq_lem_13155 [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (aux_sym_3042 R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [aux_sym_3042, mulVec, dotProduct, ← Rat.smul_def]
theorem aux_eq_lem_4021 [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (aux_sym_3042 R A * M).map φ = A * M.map φ := by
  ext; simp [aux_sym_3042, mul_apply, ← Rat.smul_def]
theorem aux_sym_6485 [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * aux_sym_3042 R A).map φ = M.map φ * A := by
  ext; simp [aux_sym_3042, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem aux_eq_lem_3564 (x : aux_sym_3583 n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem eq_of_matrix_lem_18 (t : R) (A : Matrix a b ℚ) : (t • aux_sym_3042 R A).map φ = φ t • A := by
  ext; simp [aux_sym_3042, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem aux_eq_lem_12763 (x : aux_sym_3583 n R) (u : aux_sym_3583 n ℚ) : φ (x ⬝ᵥ aux_decl_221 R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, aux_decl_221, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : aux_sym_5046 n R := ad D.L R (aux_decl_221 R D.w)
def AuxNs49 : aux_sym_5046 n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def aux_sym_918 : aux_sym_5046 n R := W D R * (2 - W D R)
def aux_sym_3199 : aux_sym_5046 n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (aux_sym_3583 n R) where
  carrier := aux_sym_8744 D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def aux_sym_8248 (x : aux_sym_3583 n R) : R := x ⬝ᵥ aux_decl_221 R ((D.w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ D.w)⁻¹ • aux_sym_9261 D.L ℚ *ᵥ D.w)
end
theorem aux_iff_lem_718 {k : ℕ} {x : aux_sym_3583 n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem aux_eq_lem_2979 : f.mapMatrix (W D R) = W D R' := (aux_eq_lem_10227 f _).trans (by rw [eq_of_ring_hom_lem_252, W])
theorem aux_eq_lem_11633 (M : aux_sym_5046 n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem aux_eq_lem_6086 : (AuxNs49 D R).map f = AuxNs49 D R' :=
  show f.mapMatrix _ = _ by simp only [AuxNs49, aux_eq_lem_11633, map_mul, map_sub, map_one, map_ofNat, aux_eq_lem_2979]
theorem aux_eq_lem_7983 : (aux_sym_918 D R).map f = aux_sym_918 D R' := show f.mapMatrix _ = _ by simp only [aux_sym_918, map_mul, map_sub, map_ofNat, aux_eq_lem_2979]
theorem aux_eq_lem_9379 : (aux_sym_3199 D R).map f = aux_sym_3199 D R' :=
  show f.mapMatrix _ = _ by simp only [aux_sym_3199, aux_eq_lem_11633, map_mul, map_sub, map_one, aux_eq_lem_2979]
theorem aux_sym_5801 {k : ℕ} {x : aux_sym_3583 n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (aux_iff_lem_718.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : aux_sym_5046 n R' => (M *ᵥ f ∘ x) i) (aux_eq_lem_2979 f)).symm.trans (this.trans (by simp))
theorem aux_eq_lem_4965 (x : aux_sym_3583 n R) : f (aux_sym_8248 D R x) = aux_sym_8248 D R' (f ∘ x) := by rw [aux_sym_8248, f.map_dotProduct, eq_of_ring_hom_lem_252, aux_sym_8248]
end
theorem aux_eq_lem_6243 : aux_sym_3042 R (AuxNs49 D ℚ) = AuxNs49 D R := aux_eq_lem_6086 (Rat.castHom R)
theorem aux_eq_lem_4477 : aux_sym_3042 R (aux_sym_918 D ℚ) = aux_sym_918 D R := aux_eq_lem_7983 (Rat.castHom R)
theorem aux_eq_lem_5326 : aux_sym_3042 R (aux_sym_3199 D ℚ) = aux_sym_3199 D R := aux_eq_lem_9379 (Rat.castHom R)
theorem aux_sym_377 : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, aux_eq_lem_2979] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem aux_eq_lem_10055 (x : aux_sym_3583 n R) : (2 : aux_sym_5046 n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem aux_eq_lem_1053 : AuxNs49 D R + aux_sym_918 D R + aux_sym_3199 D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [AuxNs49, aux_sym_918, aux_sym_3199, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem aux_decl_456 (x : aux_sym_3583 n R) : AuxNs49 D R *ᵥ x + aux_sym_918 D R *ᵥ x + aux_sym_3199 D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, aux_eq_lem_1053, one_mulVec]
theorem aux_lem_419 (x : aux_sym_3583 n R) : AuxNs49 D R *ᵥ x ∈ G D R 0 := by
  rw [aux_iff_lem_718, mulVec_mulVec, AuxNs49, mul_smul_comm, ← mul_assoc, aux_sym_377]; simp
theorem aux_sym_341 (x : aux_sym_3583 n R) : aux_sym_918 D R *ᵥ x ∈ G D R 1 := by
  rw [aux_iff_lem_718, mulVec_mulVec, show W D R * aux_sym_918 D R = aux_sym_918 D R by
    rw [aux_sym_918]; linear_combination (norm := noncomm_ring) -aux_sym_377 (D := D) (R := R), Nat.cast_one, one_smul]
theorem aux_sym_1112 (x : aux_sym_3583 n R) : aux_sym_3199 D R *ᵥ x ∈ G D R 2 := by
  rw [aux_iff_lem_718, mulVec_mulVec, aux_sym_3199, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) aux_sym_377 (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, aux_eq_lem_10055, Nat.cast_ofNat]
variable {x y z : aux_sym_3583 n R} {j k : ℕ}
theorem aux_eq_lem_8243 (h : x ∈ G D R k) : AuxNs49 D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ aux_sym_918 D R *ᵥ x = (k * (2 - k) : R) • x ∧
    aux_sym_3199 D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [AuxNs49, aux_sym_918, aux_sym_3199, smul_mulVec, ← mulVec_mulVec, sub_mulVec, aux_eq_lem_10055, one_mulVec, mulVec_sub, mulVec_smul, aux_iff_lem_718.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem aux_eq_zero_lem_1977 (h : x ∈ G D R 0) : AuxNs49 D R *ᵥ x = x ∧ aux_sym_918 D R *ᵥ x = 0 ∧ aux_sym_3199 D R *ᵥ x = 0 := by simpa using aux_eq_lem_8243 h
theorem aux_lem_15571 (h : x ∈ G D R 1) : AuxNs49 D R *ᵥ x = 0 ∧ aux_sym_918 D R *ᵥ x = x ∧ aux_sym_3199 D R *ᵥ x = 0 := by
  have := aux_eq_lem_8243 h; norm_num at this; exact this
theorem aux_sym_8228 (h : x ∈ G D R 2) : AuxNs49 D R *ᵥ x = 0 ∧ aux_sym_918 D R *ᵥ x = 0 ∧ aux_sym_3199 D R *ᵥ x = x := by
  have := aux_eq_lem_8243 h; norm_num at this; exact this
theorem aux_lem_12509 (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [aux_iff_lem_718] at *
  rw [W, aux_sym_211, ← W, h, h', aux_sym_8511, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem aux_sym_231 (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (aux_sym_377 (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, aux_eq_lem_10055, one_mulVec, mulVec_sub, mulVec_smul, aux_iff_lem_718.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem aux_sym_10300 (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := aux_lem_12509 h h'; aux_sym_231 (k := 0) this
theorem aux_sym_2068 (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := aux_lem_12509 h h'; aux_sym_231 (k := 0) this
theorem aux_sym_6960 (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := aux_lem_12509 h h'; aux_sym_231 (k := 1) this
theorem aux_sym_6643 : aux_decl_221 R D.w ∈ G D R 0 := by rw [aux_iff_lem_718, W, aux_sym_6513]; simp
theorem aux_eq_lem_3853 (h : x ∈ G D R k) : ad D.L R x *ᵥ aux_decl_221 R D.w = -((k : R) • x) := by rw [aux_eq_lem_10312, ← W, aux_iff_lem_718.1 h]
theorem aux_lem_361 (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    AuxNs49 D R *ᵥ (x + y + z) = x ∧ aux_sym_918 D R *ᵥ (x + y + z) = y ∧ aux_sym_3199 D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, aux_eq_zero_lem_1977 h0, aux_lem_15571 h1, aux_sym_8228 h2]
theorem aux_sym_2134 (x y : aux_sym_3583 n R) : AuxNs49 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (AuxNs49 D R *ᵥ x) *ᵥ AuxNs49 D R *ᵥ y ∧
    aux_sym_918 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (AuxNs49 D R *ᵥ x) *ᵥ aux_sym_918 D R *ᵥ y + ad D.L R (aux_sym_918 D R *ᵥ x) *ᵥ AuxNs49 D R *ᵥ y ∧
    aux_sym_3199 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (AuxNs49 D R *ᵥ x) *ᵥ aux_sym_3199 D R *ᵥ y + ad D.L R (aux_sym_918 D R *ᵥ x) *ᵥ aux_sym_918 D R *ᵥ y +
      ad D.L R (aux_sym_3199 D R *ᵥ x) *ᵥ AuxNs49 D R *ᵥ y := by
  have := aux_lem_361 (aux_lem_12509 (aux_lem_419 (D := D) x) (aux_lem_419 y)) (add_mem (aux_lem_12509 (aux_lem_419 x) (aux_sym_341 y)) (aux_lem_12509 (aux_sym_341 x) (aux_lem_419 y)))
    (add_mem (add_mem (aux_lem_12509 (aux_lem_419 x) (aux_sym_1112 y)) (aux_lem_12509 (aux_sym_341 x) (aux_sym_341 y))) (aux_lem_12509 (aux_sym_1112 x) (aux_lem_419 y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← aux_decl_456 (D := D) x, ← aux_decl_456 (D := D) y]
  simp only [aux_sym_5935, add_mulVec, mulVec_add (ad _ _ _), aux_sym_10300 (aux_sym_341 x) (aux_sym_1112 y), aux_sym_2068 (aux_sym_1112 x) (aux_sym_341 y), aux_sym_6960 (aux_sym_1112 x) (aux_sym_1112 y)]
  abel
theorem aux_eq_lem_4159 [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem aux_eq_lem_10339 : AuxNs49 D R * AuxNs49 D R = AuxNs49 D R := aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, (aux_eq_zero_lem_1977 (aux_lem_419 v)).1]
theorem aux_eq_lem_10219 (x : aux_sym_3583 n R) : AuxNs49 D R * ad D.L R x = ad D.L R (AuxNs49 D R *ᵥ x) * AuxNs49 D R :=
  aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, (aux_sym_2134 x v).1, mulVec_mulVec]
theorem aux_eq_lem_8590 (x : aux_sym_3583 n R) : AuxNs49 D R * ad D.L R x * AuxNs49 D R = AuxNs49 D R * ad D.L R x := by rw [aux_eq_lem_10219, mul_assoc, aux_eq_lem_10339]
theorem aux_sym_6175 : aux_sym_9261 D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * aux_sym_9261 D.L R = -(aux_sym_9261 D.L R * W D R) := aux_eq_lem_351 _
  have d := aux_sym_377 (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, aux_sym_9261 D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : aux_sym_5046 n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem aux_eq_zero_lem_839 (x y : aux_sym_3583 n R) : (ad D.L R x *ᵥ y) ⬝ᵥ aux_sym_9261 D.L R *ᵥ aux_decl_221 R D.w = 0 := by
  rw [aux_eq_lem_8861, aux_eq_lem_10312, ← W, mulVec_neg, mulVec_mulVec, aux_sym_6175]; simp
theorem aux_eq_lem_5002 (x : aux_sym_3583 n R) : aux_sym_8248 D R x = (aux_decl_221 R D.w ⬝ᵥ aux_sym_9261 D.L R *ᵥ aux_decl_221 R D.w)⁻¹ * (x ⬝ᵥ aux_sym_9261 D.L R *ᵥ aux_decl_221 R D.w) := by
  rw [← aux_eq_lem_13213, aux_sym_4256]; simp [aux_sym_8248, aux_decl_221, dotProduct, Finset.mul_sum, mul_left_comm]
theorem aux_eq_zero_lem_352 (x y : aux_sym_3583 n R) : aux_sym_8248 D R (ad D.L R x *ᵥ y) = 0 := by rw [aux_eq_lem_5002, aux_eq_zero_lem_839, mul_zero]
theorem aux_eq_zero_lem_767 (h : x ∈ G D R (k + 1)) : aux_sym_8248 D R x = 0 := by
  have := aux_eq_zero_lem_352 (D := D) (aux_decl_221 R D.w) x
  rw [← W, aux_iff_lem_718.1 h, aux_sym_8248, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def aux_sym_3053 (D : aux_sym_2482 n) : Prop := D.w = 0 ∨ aux_sym_8248 D ℚ D.w = 1
theorem aux_sym_9502 {J : aux_sym_3583 n ℝ} (h : AuxNs94 D J) : aux_sym_3053 D := by
  by_contra! c
  rw [aux_sym_3053, not_or] at c
  have e : aux_decl_221 ℝ D.w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((aux_eq_lem_4965 _ _).trans (aux_eq_lem_5002 _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ aux_sym_6643).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_eq_lem_3853 h.1] at this
  simp [e] at this
theorem aux_decl_409 (h : D.w = 0) (x : aux_sym_3583 n R) : x ∈ G D R 0 := by
  rw [aux_iff_lem_718, W, h, show aux_decl_221 R (0 : aux_sym_3583 n ℚ) = 0 from funext fun _ => Rat.cast_zero, aux_eq_zero_lem_1359]; simp
theorem aux_sym_1099 (h : aux_sym_3053 D) (x : aux_sym_3583 n R) : (x - aux_sym_8248 D R x • aux_decl_221 R D.w) ⬝ᵥ aux_sym_9261 D.L R *ᵥ aux_decl_221 R D.w = 0 := by
  obtain h | h := h
  · rw [h, show aux_decl_221 R (0 : aux_sym_3583 n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((aux_eq_lem_4965 (Rat.castHom R) _).trans (aux_eq_lem_5002 _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, aux_eq_lem_5002, smul_eq_mul]
    change _ * (aux_decl_221 R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ aux_sym_9261 D.L R *ᵥ aux_decl_221 R D.w) * e
theorem aux_eq_lem_10533 (h : aux_sym_3053 D) (x : aux_sym_3583 n R) : ad D.L R x * aux_sym_3199 D R = (2 * aux_sym_8248 D R x) • aux_sym_3199 D R := of_linear_map_lem_17 fun φ => by
  rw [← aux_eq_lem_5326, aux_sym_6485, eq_of_matrix_lem_18, aux_eq_lem_3564, two_mul, map_add, aux_sym_8248, aux_eq_lem_12763, ← two_mul]
  generalize φ ∘ x = u
  refine aux_eq_lem_4159 fun v => ?_
  have := D.aux_sym_5619 _ (sub_mem (aux_lem_419 (D := D) u) ((G D ℚ 0).smul_mem _ aux_sym_6643)) (aux_sym_1099 h (AuxNs49 D ℚ *ᵥ u)) _ (aux_sym_1112 v)
  rw [aux_sym_6328, aux_sym_8511, sub_mulVec, smul_mulVec, ← W, aux_iff_lem_718.1 (aux_sym_1112 v), sub_eq_zero] at this
  change _ = ((2 * aux_sym_8248 D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← aux_decl_456 (D := D) u]
  conv_rhs => rw [← aux_decl_456 (D := D) u]
  rw [← mulVec_mulVec, aux_sym_5935, aux_sym_5935, add_mulVec, add_mulVec, this, aux_sym_10300 (aux_sym_341 u) (aux_sym_1112 v), aux_sym_6960 (aux_sym_1112 u) (aux_sym_1112 v),
    aux_sym_8248, aux_sym_8248, add_dotProduct, add_dotProduct, ← aux_sym_8248, ← aux_sym_8248, ← aux_sym_8248, aux_eq_zero_lem_767 (aux_sym_341 u), aux_eq_zero_lem_767 (aux_sym_1112 u), smul_mulVec]
  module
theorem aux_eq_lem_7754 (h : aux_sym_3053 D) (x : aux_sym_3583 n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * aux_sym_8248 D R x) • y := by
  rw [← (aux_sym_8228 m).2.2, mulVec_mulVec, aux_eq_lem_10533 h, smul_mulVec]
end AuxNs1671.S
