import Proofs.MvPolynomial.MvpolyMatrixDet48

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset
variable {n : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem aux_lem_10768 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem aux_sym_4242 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def aux_sym_5248 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem aux_eq_lem_15803 (x : Fin n → R) : ad L R x = aux_sym_5248 L R x := rfl

theorem aux_eq_lem_5927 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  aux_sym_4242 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem aux_eq_lem_10312 (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem trace_eq_lem_82 (x y : Fin n → R) : x ⬝ᵥ aux_sym_9261 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, aux_sym_9261 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [aux_sym_9261, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_13520 : (aux_sym_9261 L R)ᵀ = aux_sym_9261 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem aux_eq_zero_lem_1453 (x : Fin n → R) : (ad L R x)ᵀ * aux_sym_9261 L R + aux_sym_9261 L R * ad L R x = 0 := aux_lem_10768 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82,
    aux_eq_lem_5927, aux_eq_lem_5927, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev aux_sym_7426 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem aux_eq_lem_4990 (γ δ : GL (Fin n) ℤ) : aux_sym_7426 R (γ * δ) = aux_sym_7426 R γ * aux_sym_7426 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_9070 : aux_sym_7426 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_10532 (γ : GL (Fin n) ℤ) : aux_sym_7426 R γ * aux_sym_7426 R γ⁻¹ = 1 ∧ aux_sym_7426 R γ⁻¹ * aux_sym_7426 R γ = 1 :=
  ⟨by rw [← aux_eq_lem_4990, mul_inv_cancel, aux_eq_lem_9070], by rw [← aux_eq_lem_4990, inv_mul_cancel, aux_eq_lem_9070]⟩

theorem aux_eq_lem_13218 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) (x : Fin n → R) :
    aux_sym_7426 R γ * ad L R x = ad L R (aux_sym_7426 R γ *ᵥ x) * aux_sym_7426 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, aux_sym_7426 R γ * aux_sym_5248 L R (Pi.single i 1) = aux_sym_5248 L R (aux_sym_7426 R γ *ᵥ Pi.single i 1) * aux_sym_7426 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * aux_sym_7426 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem aux_eq_lem_8366 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) (x : Fin n → R) :
    ad L R (aux_sym_7426 R γ *ᵥ x) = aux_sym_7426 R γ * ad L R x * aux_sym_7426 R γ⁻¹ := by rw [aux_eq_lem_13218 h, mul_assoc, (aux_eq_lem_10532 γ).1, mul_one]

theorem aux_eq_lem_15457 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) : (aux_sym_7426 R γ)ᵀ * aux_sym_9261 L R * aux_sym_7426 R γ = aux_sym_9261 L R := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_8366 h u, mul_assoc,
    aux_eq_lem_8366 h v, ← mul_assoc (aux_sym_7426 R γ⁻¹), ← mul_assoc (aux_sym_7426 R γ⁻¹), (aux_eq_lem_10532 γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (aux_eq_lem_10532 γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem det_ne_zero_lem_7 (h : J₀ ∈ aux_sym_8060 L) : (aux_sym_9261 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (aux_sym_9261 L S).det = ((aux_sym_9261 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem aux_eq_zero_lem_300 (h : J₀ ∈ aux_sym_8060 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 h) (funext fun i => by
    have := trace_eq_lem_82 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem aux_injective_lem_139 (h : J₀ ∈ aux_sym_8060 L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (aux_sym_5248 L R)).2 fun _ => aux_eq_zero_lem_300 h
theorem eq_of_matrix_lem_467 (h : J₀ ∈ aux_sym_8060 L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (det_ne_zero_lem_7 (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ aux_sym_5248 L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ aux_sym_9261 L R *ᵥ y = (ad L R x * δ).trace := ⟨(aux_sym_9261 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (aux_lem_10768 fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [trace_eq_lem_82, aux_eq_lem_5927] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, trace_eq_lem_82, trace_eq_lem_82, d, aux_eq_lem_5927]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem aux_sym_5935 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (aux_sym_5248 L R).map_add x y
theorem aux_sym_6328 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (aux_sym_5248 L R).map_sub x y
theorem aux_eq_lem_14178 (x : Fin n → R) : ad L R (-x) = -ad L R x := (aux_sym_5248 L R).map_neg x
theorem aux_sym_8511 (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (aux_sym_5248 L R).map_smul c x
theorem aux_eq_zero_lem_1359 : ad L R 0 = 0 := (aux_sym_5248 L R).map_zero
theorem sum_eq_of_finset_lem_161 {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (aux_sym_5248 L R) x s
theorem aux_sym_211 (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem aux_eq_lem_3627 (x y : Fin n → R) : x ⬝ᵥ aux_sym_9261 L R *ᵥ y = y ⬝ᵥ aux_sym_9261 L R *ᵥ x := by rw [trace_eq_lem_82, trace_eq_lem_82, trace_mul_comm]
theorem aux_eq_lem_351 (x : Fin n → R) : (ad L R x)ᵀ * aux_sym_9261 L R = -(aux_sym_9261 L R * ad L R x) := eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 x)
theorem aux_eq_lem_8861 (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ aux_sym_9261 L R *ᵥ v = -(u ⬝ᵥ aux_sym_9261 L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, aux_eq_lem_351, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def aux_sym_10576 (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem aux_sym_10576.aux_sym_1028 (h : aux_sym_10576 L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem aux_sym_10576.mul (h : aux_sym_10576 L g) (h' : aux_sym_10576 L g') : aux_sym_10576 L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem aux_sym_10576.aux_eq_lem_13733 (h : aux_sym_10576 L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem aux_sym_10576.aux_decl_130 (h : aux_sym_10576 L g) (e : g * g' = 1) : aux_sym_10576 L g' := fun x => by
  have := h.aux_eq_lem_13733 e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem aux_sym_10576.aux_sym_9261 (h : aux_sym_10576 L g) (e : g * g' = 1) : gᵀ * aux_sym_9261 L R * g = aux_sym_9261 L R := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, h.aux_eq_lem_13733 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem aux_sym_6513 (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := aux_eq_lem_10312 (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem aux_lem_4387 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, aux_eq_lem_14178, aux_eq_lem_5927] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem aux_sym_9415 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * aux_lem_4387 h x
variable (L) in
def aux_sym_2332 (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem aux_eq_lem_13542 : aux_sym_2332 L y *ᵥ y = y := by
  rw [aux_sym_2332, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_sym_6513, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem aux_sym_10576.aux_sym_2332 {g g' : Matrix (Fin n) (Fin n) R} (a : aux_sym_10576 L g) (e : g * g' = 1) : aux_sym_2332 L (g *ᵥ y) = g * aux_sym_2332 L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [aux_sym_6671.L.aux_sym_2332, a.aux_eq_lem_13733 e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem aux_eq_lem_5418 : aux_sym_2332 L y * aux_sym_2332 L y = 1 := by
  simp only [aux_sym_2332, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem aux_eq_lem_10332 : aux_sym_2332 L y * ad L R y = -ad L R y := by
  simp only [aux_sym_2332, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem aux_eq_lem_15868 : ad L R y * aux_sym_2332 L y = -ad L R y := by
  simp only [aux_sym_2332, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem aux_lem_19859 : aux_sym_10576 L (aux_sym_2332 L y) := fun x => by
  have : ad L R (aux_sym_2332 L y *ᵥ x) = aux_sym_2332 L y * ad L R x * aux_sym_2332 L y := by
    simp only [aux_sym_2332, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, aux_sym_5935, aux_eq_lem_5927]
    linear_combination (norm := noncomm_ring) -4 * aux_sym_9415 h x
  rw [this, mul_assoc, aux_eq_lem_5418 h, mul_one]
end
theorem complex_eq_lem_106 (x : Fin n → ℝ) : ad L ℂ (aux_sym_135 x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, aux_sym_135, Matrix.sum_apply]
theorem eq_of_matrix_lem_759 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : aux_sym_135 (A *ᵥ x) = A.map ofReal *ᵥ aux_sym_135 x := by
  ext i; simp [aux_sym_135, mulVec, dotProduct]
theorem complex_eq_lem_278 : aux_sym_9261 L ℂ = (aux_sym_9261 L ℝ).map ofReal := by ext i j; simp [aux_sym_9261]
theorem complex_eq_lem_155 {y : Fin n → ℝ} (h : y ∈ aux_sym_8060 L) : ad L ℂ (aux_sym_135 y) ^ 3 = -ad L ℂ (aux_sym_135 y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [complex_eq_lem_106]; exact this
theorem aux_sym_10576.aux_sym_8060 {g g' : Matrix (Fin n) (Fin n) ℝ} (a : aux_sym_10576 L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ aux_sym_8060 L) : g *ᵥ y ∈ aux_sym_8060 L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.aux_eq_lem_13733 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(aux_sym_6671.aux_sym_9261 L ℝ * aux_sym_6671.L.aux_sym_2332 L y) * g').PosDef at this
    change (-(aux_sym_6671.aux_sym_9261 L ℝ * aux_sym_6671.L.aux_sym_2332 L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.aux_sym_2332 e]
    linear_combination (norm := noncomm_ring) (a.aux_decl_130 e).aux_sym_9261 e' * g * aux_sym_6671.L.aux_sym_2332 L y * g' - g'ᵀ * aux_sym_6671.aux_sym_9261 L ℝ * e' * aux_sym_6671.L.aux_sym_2332 L y * g'

end aux_sym_6671.L
