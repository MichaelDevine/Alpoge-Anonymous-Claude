import Proofs.Matrix.MatrixSubmoduleLinIndepEq9
import Proofs.Matrix.MatrixSubmoduleLinearMap117
import Proofs.Matrix.MatrixDetSubalgebra2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule40

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.N
open Matrix Complex aux_sym_6671 aux_sym_6671.aux_sym_2902.AuxNs2056
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toC)
open aux_sym_9078.AuxNs20.aux_sym_1701 (aux_sym_8258 eq_zero_of_matrix_complex_lem aux_sym_5707 of_matrix_lem_149)
variable {g : ℕ}

structure aux_sym_4414 (D : AuxStruct54) (π : aux_sym_3628 g → aux_sym_3583 D.n ℝ) (n : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 D.n ℂ) : Prop where
  mem : ∀ τ ∈ aux_sym_5808 g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, D.aux_sym_1065 (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : aux_sym_3628 g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  aux_sym_2926 : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, aux_sym_9078.AuxNs143 c τ → ‖n τ + (2 * I) • aux_sym_135 (π τ)‖ ≤ C
  inj : ∀ τ ∈ aux_sym_5808 g, ∀ S : aux_sym_3628 g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem aux_lem_12508 {c : ℝ} (hc : 0 < c) {τ : aux_sym_3628 g} (h : aux_sym_9078.AuxNs143 c τ) : aux_sym_9078.AuxNs20.AuxNs1402 (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def aux_sym_267 : Matrix (Fin g) (Fin g) ℝ →+* aux_sym_3628 g := ofRealHom.mapMatrix
theorem aux_eq_lem_9296 (τ : aux_sym_3628 g) : τ = aux_sym_267 (τ.map re) + I • aux_sym_267 (τ.map im) ∧ toC (aux_sym_822 τ) = fromBlocks (aux_sym_267 (τ.map re) * aux_sym_267 (τ.map im)⁻¹)
    (-(aux_sym_267 (τ.map im) + aux_sym_267 (τ.map re) * aux_sym_267 (τ.map im)⁻¹ * aux_sym_267 (τ.map re))) (aux_sym_267 (τ.map im)⁻¹) (-(aux_sym_267 (τ.map im)⁻¹ * aux_sym_267 (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [aux_sym_267, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem aux_eq_lem_1074 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : toC (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ ∧ aux_sym_9036 τ * toC (aux_sym_822 τ) = -I • aux_sym_9036 τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg aux_sym_267 (mul_nonsing_inv _ u)
  have b := congrArg aux_sym_267 (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := aux_eq_lem_9296 τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize aux_sym_267 (τ.map re) = X, aux_sym_267 (τ.map im) = Y, aux_sym_267 (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : aux_sym_3628 g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [aux_sym_9036, aux_sym_1179, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem aux_eq_lem_8388 (τ : aux_sym_3628 g) : aux_sym_1179 τ * fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) + fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) * aux_sym_9036 τ = 1 := by
  rw [aux_sym_9036, aux_sym_1179, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem aux_eq_lem_3940 (τ S : aux_sym_3628 g) : aux_sym_8258 S * aux_sym_1179 τ = aux_sym_1179 (τ + S) - aux_sym_1179 τ ∧ aux_sym_9036 τ * aux_sym_8258 S = aux_sym_9036 (τ - S) - aux_sym_9036 τ ∧ aux_sym_9036 τ * aux_sym_8258 S * aux_sym_1179 τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_5707, aux_sym_1179, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [aux_sym_1179]
  · rw [aux_sym_5707, aux_sym_9036, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [aux_sym_9036]
  · simp [aux_sym_5707, aux_sym_9036, aux_sym_1179, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem of_matrix_lem_34 {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : aux_sym_9078.aux_sym_2941 (fromBlocks 0 S 0 0) := by
  simp [aux_sym_9078.aux_sym_2941, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def aux_sym_304 (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : AuxNs196 g ℂ :=
  fromBlocks (I • (aux_sym_267 p.1 * aux_sym_267 p.2)) (aux_sym_267 p.1 - I • (aux_sym_267 p.1 * aux_sym_267 p.2 * aux_sym_267 p.1)) (I • aux_sym_267 p.2) (-I • (aux_sym_267 p.2 * aux_sym_267 p.1))
theorem continuous_lem_68 : Continuous (aux_sym_304 (g := g)) := by
  have r : Continuous (aux_sym_267 (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold aux_sym_304
  fun_prop

theorem aux_sym_344 {D : AuxStruct54} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {π : aux_sym_3628 g → aux_sym_3583 D.n ℝ} (s : aux_sym_2902.linearMapSumDef_7 D ρ π) : ∃ n, aux_sym_4414 D π n := by
  obtain ⟨b, -, h⟩ := eq_of_linear_map_lem_29 s
  have j := h.aux_sym_9417 (R := ℂ)
  obtain ⟨l, hl⟩ := (aux_sym_74 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (aux_sym_74 ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 D.n ℂ) (E : aux_sym_3628 g →ₗ[ℂ] AuxNs196 g ℂ), (∀ S, aux_sym_74 ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : aux_sym_3628 g, S.IsSymm → E S = aux_sym_8258 S := by
    let σ : aux_sym_3628 g →ₗ[ℂ] aux_sym_3628 g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ aux_sym_8258 ∘ₗ σ, aux_sym_8258 ∘ₗ σ, fun S => ?_, fun _ _ => eq_zero_of_matrix_complex_lem _ _, fun S u => congrArg aux_sym_8258 ?_⟩
    · obtain ⟨x, e⟩ := h.aux_eq_lem_4432 (A := aux_sym_8258 (σ S)) (of_matrix_lem_34 (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change aux_sym_74 ℂ b (l (aux_sym_8258 (σ S))) = aux_sym_8258 (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have aux_sym_7858 : ∀ S S' (A : AuxNs196 g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have aux_sym_755 : ∀ S x, aux_sym_74 ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * aux_sym_74 ℂ b x * (1 - E S) := fun S x => by
    simp only [aux_sym_8411.complex_eq_lem_11, map_add, map_smul, h.aux_sym_1028, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, aux_sym_7858, mul_one, one_mul,
      mul_zero]
    module
  have aux_sym_6595 : ∀ τ ∈ aux_sym_5808 g, aux_sym_74 ℂ b (aux_sym_135 (π τ)) = (2 : ℂ)⁻¹ • toC (aux_sym_822 τ) := fun τ t => by
    rw [h.aux_sym_822 τ t, show aux_sym_135 (π τ) = ofRealHom ∘ π τ from rfl, ← eq_of_ring_hom_lem_126]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => aux_decl_794 fun x => j ?_, fun S S' => aux_decl_794 fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.MatrixDetNs5.aux_eq_lem_16417 (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.aux_sym_1028, e0, mul_sub, sub_mul, mul_assoc, e1, aux_sym_7858, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, aux_sym_755, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, aux_sym_7858, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := aux_eq_lem_1074 t
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_1074 t'
    have c1 : (1 - aux_sym_8258 (τ' - τ)) * aux_sym_1179 τ' = aux_sym_1179 τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (aux_eq_lem_3940 _ _).1]; simp
    have c2 : (1 + aux_sym_8258 (τ' - τ)) * aux_sym_1179 τ = aux_sym_1179 τ' := by rw [Matrix.add_mul, (aux_eq_lem_3940 _ _).1]; simp
    have aux_sym_10146 : aux_sym_9036 τ' * (1 + aux_sym_8258 (τ' - τ)) = aux_sym_9036 τ := by rw [Matrix.mul_add, (aux_eq_lem_3940 _ _).2.1]; simp
    have aux_sym_10046 : aux_sym_9036 τ * (1 - aux_sym_8258 (τ' - τ)) = aux_sym_9036 τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (aux_eq_lem_3940 _ _).2.1]; simp
    rw [AuxStruct54.aux_sym_905, h.aux_sym_1028, map_smul, map_sub, aux_sym_755, aux_sym_6595 τ t, aux_sym_6595 τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (aux_sym_822 τ') - (1 + aux_sym_8258 (τ' - τ)) * toC (aux_sym_822 τ) * (1 - aux_sym_8258 (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * aux_sym_1179 τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, aux_sym_8407, sub_self]
    have d2 : aux_sym_9036 τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_10146, a2, Matrix.smul_mul, aux_sym_10046, aux_sym_6691, sub_self]
    have d3 : toC (aux_sym_822 τ') * V = I • V := by
      rw [← one_mul V, ← aux_eq_lem_8388 τ', add_mul, Matrix.mul_assoc _ (aux_sym_9036 τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), aux_sym_8407, Matrix.smul_mul]
    have aux_sym_5663 : V * toC (aux_sym_822 τ') = -I • V := by
      rw [← mul_one V, ← aux_eq_lem_8388 τ', mul_add, ← Matrix.mul_assoc V (aux_sym_1179 τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (aux_sym_9036 τ'), aux_sym_6691, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, aux_sym_5663]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.aux_sym_625 _ (of_matrix_lem_34 (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← eq_of_ring_hom_lem_126, e]
    ext (p | p) (q | q) <;> simp [aux_sym_5707, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ aux_sym_304) (l.continuous_of_finiteDimensional.comp continuous_lem_68).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, aux_sym_7014, -, aux_sym_2634⟩ := of_matrix_lem_149 (τ.map im) _ (mul_pos hc hc) (aux_lem_12508 hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => aux_sym_2634 p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, aux_sym_6595 _ t.1, (aux_eq_lem_9296 τ).2, inv_eq_right_inv aux_sym_7014, aux_sym_5707, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (aux_sym_304 (τ.map re, Z))
    rw [aux_sym_304]
    congr 2
    · conv_lhs => lhs; rw [(aux_eq_lem_9296 τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := aux_eq_lem_1074 t
    have f : ∀ x, aux_sym_9036 τ * aux_sym_74 ℂ b (D.aux_sym_905 (π τ) *ᵥ x) * aux_sym_1179 τ = -I • (aux_sym_9036 τ * aux_sym_74 ℂ b x * aux_sym_1179 τ) := fun x => by
      rw [AuxStruct54.aux_sym_905, h.aux_sym_1028, aux_sym_6595 τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => aux_sym_9036 τ * aux_sym_74 ℂ b x * aux_sym_1179 τ) k
    simp only [AuxStruct54.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (aux_eq_lem_3940 τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end AuxNs1671.N
