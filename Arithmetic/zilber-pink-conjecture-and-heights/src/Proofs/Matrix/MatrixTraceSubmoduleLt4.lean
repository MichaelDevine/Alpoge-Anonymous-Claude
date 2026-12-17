import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt
import Proofs.Matrix.MatrixTraceSubmodule2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10
import Proofs.Matrix.MatrixSubmoduleLinearMap59
import Proofs.Matrix.MatrixSubmoduleSubmonoid
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix aux_sym_9078
open aux_sym_9078.aux_sym_6091 (aux_sym_5701)
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (AuxNs283 submoduleDef_124 auxDef_10392)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 mem_of_matrix_submodule_lem_8 aux_sym_9370 aux_lem_11776 aux_eq_lem_13394)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem trace_lt_lem_7 (l1 : AuxNs382) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {z : AuxNs196 g ℝ} (h : z * aux_sym_822 τ = aux_sym_822 τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := aux_sym_9078.aux_sym_6091.G.aux_lem_13115 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have aux_sym_5952 := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(aux_sym_822 τ * J (Fin g) ℝ)) (by
    unfold aux_sym_9137; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - aux_sym_5952), transpose_transpose,
    show zᵀ * aux_sym_9137 τ * z * -(aux_sym_822 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold aux_sym_9137
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * aux_sym_822 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem aux_lem_13354 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1305 : aux_sym_2859.aux_sym_849) : auxDef_10392 := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : AuxNs196 g ℤ →+* AuxNs196 g ℝ := (Int.castRingHom ℝ).mapMatrix
  have h_step_33103 : ∀ z, toR (aux_sym_345 z) = φ z := fun z => by ext i j; simp [toR, aux_sym_345, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, aux_sym_918.aux_eq_lem_14113, map_one]
  let A : AddSubgroup (AuxNs196 g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * aux_sym_822 τ = aux_sym_822 τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(aux_sym_1247 g).1, (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, h_step_33103, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * aux_sym_822 τ * e1
      + e1 * (aux_sym_822 τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := aux_sym_918.aux_lem_509 x
  have key := aux_sym_1305 A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, aux_sym_918.aux_eq_lem_1484, mul_one] using this
    have a2 := congrArg aux_sym_345 a1
    rw [aux_sym_918.aux_sym_2869, aux_sym_918.aux_sym_2869, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := trace_lt_lem_7 l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← aux_sym_918.eq_of_ring_hom_lem_8 (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := aux_sym_918.aux_eq_lem_14113 γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← h_step_33103, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def aux_decl_679 (g r : ℕ) (R : Type) [CommRing R] : (aux_sym_6975 g × Fin r → R) ≃ₗ[R] aux_sym_2832.aux_sym_8656 g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem aux_eq_lem_13880 (x : aux_sym_6975 g × Fin r → R) (p j) : aux_decl_679 g r R x p j = x (p, j) := rfl
theorem matrix_eq_lem_44 (A : AuxNs196 g R) (x : aux_sym_6975 g × Fin r → R) :
    aux_decl_679 g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * aux_decl_679 g r R x := by
  ext p j
  simp [aux_eq_lem_13880, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := aux_sym_6975 g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem aux_eq_lem_3732 (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (x : aux_sym_6975 g × Fin r → R) :
    AuxNs283 (fun j k => of fun p q => P (p, j) (q, k)) (aux_decl_679 g r R x) = aux_decl_679 g r R (P *ᵥ x) := by
  ext p j
  simp [AuxNs283, aux_eq_lem_13880, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := aux_sym_6975 g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem matrix_eq_lem_262 (A : AuxNs196 g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem aux_eq_lem_16406 (A B : AuxNs196 g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem matrix_eq_lem_327 (A : AuxNs196 g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem aux_eq_lem_14174 {R' : Type} [CommRing R'] (f : R →+* R') (A : AuxNs196 g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem aux_lem_14078 (l1 : AuxNs382) (e1 : aux_sym_2859.aux_sym_10280) : submoduleDef_124 := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (aux_sym_6975 g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX h_step_39911 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_step_39911.1
  have aux_sym_8258 : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [aux_eq_lem_16406, J_squared, matrix_eq_lem_262, one_kronecker_one]
  have aux_sym_9407 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (aux_eq_lem_14174 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have aux_sym_5643 : ∀ (A : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℝ) x y,
      aux_sym_2859.aux_sym_165 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [aux_sym_2859.aux_sym_165, aux_sym_9407, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have aux_sym_1323 : (aux_sym_822 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = aux_sym_9137 τ ⊗ₖ 1 := by
    rw [matrix_eq_lem_327, aux_eq_lem_16406, eq_neg_of_add_eq_zero_left a2]; rfl
  have aux_sym_1492 := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ aux_sym_4713 𝔥, ∀ y ∈ aux_sym_9204 ℝ B, Y * y ∈ aux_sym_9204 ℝ B := fun Y hY y hy =>
    aux_sym_9078.aux_sym_10572.aux_lem_20155 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : AuxNs196 g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact mem_of_matrix_submodule_lem_21 ⟨⟨(aux_sym_3549 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (aux_sym_9370 (K := ℝ) A b).subst (motive := (· ∈ aux_sym_9204 ℝ B)) (aux_sym_8489 (hB A hA b hb))) y hy)
  have h_step_55530 : ∀ Y ∈ aux_sym_4713 𝔥, ∀ x ∈ (aux_sym_9204 ℝ B).comap (aux_decl_679 g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (aux_sym_9204 ℝ B).comap (aux_decl_679 g r ℝ).toLinearMap := fun Y hY x hx => by
    show aux_decl_679 g r ℝ _ ∈ aux_sym_9204 ℝ B
    rw [matrix_eq_lem_44]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, aux_sym_838, -, aux_sym_7726⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (aux_sym_822 τ ⊗ₖ 1) ((aux_sym_9204 ℝ B).comap (aux_decl_679 g r ℝ).toLinearMap) X
    ⟨by rw [matrix_eq_lem_327, J_transpose, matrix_eq_lem_262], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, aux_sym_8258, neg_neg]),
      by rw [aux_eq_lem_16406, a1, matrix_eq_lem_262, one_kronecker_one], fun x y => by
        rw [aux_sym_5643, aux_sym_5643, aux_sym_1323, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 aux_sym_1492.1).eq, dotProduct_comm],
      fun x hx => by rw [aux_sym_2859.aux_sym_1914, aux_sym_5643, aux_sym_1323]; simpa using aux_sym_1492.dotProduct_mulVec_pos hx⟩
    ⟨aux_sym_8258 ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => mem_of_matrix_submodule_lem_21 (aux_decl_679 g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := aux_sym_918.aux_lem_739 fun p : aux_sym_6975 g × Fin r => b p.1 p.2
      have e : aux_sym_2859.aux_sym_529 z = (F : ℝ) • (aux_decl_679 g r ℝ).symm (aux_sym_3549 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (aux_sym_8489 (K := ℝ) hb)) _ hx) (h_step_55530 _ h_step_39911.2.2)
  have cast : ∀ x : aux_sym_2832.aux_sym_8656 g r ℚ, aux_sym_3549 ℝ (AuxNs283 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      aux_decl_679 g r ℝ (aux_sym_2859.aux_sym_4062 P *ᵥ (aux_decl_679 g r ℝ).symm (aux_sym_3549 ℝ x)) := fun x => by
    rw [show x = aux_decl_679 g r ℚ ((aux_decl_679 g r ℚ).symm x) from rfl, aux_eq_lem_3732]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_of_matrix_submodule_lem_8 (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => aux_lem_11776 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (aux_sym_8489 (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (aux_sym_7726 _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (aux_sym_2859.aux_sym_4062 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← aux_sym_5643, aux_sym_838, aux_sym_2859.aux_sym_165, aux_sym_9407, mulVec_mulVec, dotProduct_comm]
  have s2 : (aux_sym_3549 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * aux_sym_3549 ℝ A ⊗ₖ 1) := by
    have := congrArg (aux_sym_3549 ℝ) (eq_neg_of_add_eq_zero_left (h_step_39911.2.1 A hA))
    rw [← neg_mul, aux_sym_9370, aux_sym_9370, ← J_transpose, aux_sym_3549, aux_sym_3549, aux_sym_3549, transpose_map, transpose_map] at this
    rw [matrix_eq_lem_327, aux_eq_lem_16406, aux_eq_lem_16406, ← matrix_eq_lem_262, ← neg_mul, ← J_transpose, ← aux_eq_lem_13394 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have aux_sym_7098 : aux_sym_2859.aux_sym_4062 P * (aux_sym_3549 ℝ A ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P) = aux_sym_3549 ℝ A ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_step_55530 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have aux_sym_9858 := congrArg transpose aux_sym_7098
  have aux_sym_4813 := aux_sym_8258 ℝ
  simp only [transpose_mul] at aux_sym_9858
  have aux_sym_2697 : aux_sym_3549 ℝ A ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P = aux_sym_2859.aux_sym_4062 P * aux_sym_3549 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize aux_sym_3549 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize aux_sym_2859.aux_sym_4062 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(aux_sym_9858 * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [aux_sym_7098] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + aux_sym_4813 * (a * p) - aux_sym_4813 * (p * a)
  refine aux_lem_11776 (K := ℝ) ?_
  rw [aux_sym_9370, aux_sym_9370]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := aux_sym_6975 g), Matrix.one_apply, aux_sym_2859.aux_sym_4062, -Fintype.sum_sum_type] using
    congrFun (congrFun aux_sym_2697 (p, j)) (q, k)

end aux_sym_2832.aux_sym_7288
