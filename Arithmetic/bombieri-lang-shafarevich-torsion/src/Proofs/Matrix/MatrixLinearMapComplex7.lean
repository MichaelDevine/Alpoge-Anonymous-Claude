import Proofs.Matrix.MatrixLinearMapRingHom5
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section aux_sym_6407
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def aux_sym_3631 (K : ℝ) (E : Module.End R (aux_decl_822 g R)) : Prop := ∀ μ y, aux_sym_5701 μ y → aux_sym_5701 (K * μ) (E y)
omit [NormOneClass R] in
theorem aux_sym_3631.mono {K K' : ℝ} {E : Module.End R (aux_decl_822 g R)} (h : aux_sym_3631 K E) (hK : K ≤ K') : aux_sym_3631 K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem aux_sym_3631.mul {K K' : ℝ} {E E' : Module.End R (aux_decl_822 g R)} (h : aux_sym_3631 K E) (h' : aux_sym_3631 K' E') : aux_sym_3631 (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem aux_sym_3631.add {K K' : ℝ} {E E' : Module.End R (aux_decl_822 g R)} (h : aux_sym_3631 K E) (h' : aux_sym_3631 K' E') : aux_sym_3631 (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact aux_lem_4824 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem aux_sym_3631.aux_sym_60 {K K' : ℝ} {E E' : Module.End R (aux_decl_822 g R)} (h : aux_sym_3631 K E) (h' : aux_sym_3631 K' E') : aux_sym_3631 (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact aux_lem_3376 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem aux_sym_3631.smul {K : ℝ} {E : Module.End R (aux_decl_822 g R)} (h : aux_sym_3631 K E) (r : R) : aux_sym_3631 (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem aux_lem_6275 : aux_sym_3631 1 (1 : Module.End R (aux_decl_822 g R)) := fun μ y hy => by rwa [one_mul]
theorem card_lem_163 {a : ℝ} {x : AuxNs196 g R} (h : aux_sym_5701 a x) : aux_sym_3631 (4 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g) * a) (aux_sym_4596 x x) :=
  fun μ y hy => aux_lem_804 (aux_lem_3376 (aux_lem_9406 (aux_lem_29361 h) hy) (aux_lem_9406 hy (aux_lem_29361 h))) (le_of_eq (by ring))
end aux_sym_6407

theorem of_complex_lem_654 {K : ℝ} {E : Module.End ℂ (aux_decl_822 g ℂ)} (h : aux_sym_3631 K E) : aux_sym_3631 ((K + 4) ^ 3) (complexDef_143 E) := by
  have h0 : aux_sym_3631 (K + 4) E := h.mono (by linarith)
  have h1 : aux_sym_3631 (K + 4) (E - (2 * I) • 1) := (h.aux_sym_60 (aux_lem_6275.smul _)).mono (by simp; norm_num)
  have h2 : aux_sym_3631 (K + 4) (E - (4 * I) • 1) := (h.aux_sym_60 (aux_lem_6275.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem aux_eq_lem_10916 {R : Type} [CommRing R] (a b : AuxNs196 g R) :
    aux_sym_4596 a a * aux_sym_4596 b b - aux_sym_4596 b b * aux_sym_4596 a a = aux_sym_4596 (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, aux_eq_lem_13019, aux_eq_lem_3405]
  noncomm_ring
theorem aux_eq_lem_551 {R : Type} [CommRing R] (r : R) (a : AuxNs196 g R) : aux_sym_4596 (r • a) (r • a) = r • aux_sym_4596 a a := by
  ext1 y
  simp only [LinearMap.smul_apply, aux_eq_lem_13019, aux_eq_lem_1125, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem aux_eq_lem_4823 (a : AuxNs196 g ℝ) (y : aux_decl_822 g ℝ) : aux_sym_4596 (toC a) (toC a) (y.map ofReal) = (aux_sym_4596 a a y).map ofReal := by
  have h : (aux_decl_677 a).map ofReal = aux_decl_677 (toC a) := eq_of_ring_hom_lem_130 ofRealHom a
  have m : ∀ u v : aux_decl_822 g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [aux_eq_lem_13019, aux_eq_lem_13019, ← h, ← m, ← m]
  ext p q
  simp

def aux_sym_1634 (τ : aux_sym_3628 g) : AuxNs196 g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem aux_eq_lem_11248 (τ : aux_sym_3628 g) : aux_sym_1634 τ * aux_sym_1634 τ = -1 := by
  rw [aux_sym_1634, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem aux_lem_15625 {τ : aux_sym_3628 g} (h : τ.IsSymm) : aux_sym_2941 (aux_sym_1634 τ) := by
  rw [aux_sym_2941, aux_sym_1634, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem aux_eq_lem_3097 (l1 : AuxNs382) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_1634 τ * toC (aux_sym_822 τ) - toC (aux_sym_822 τ) * aux_sym_1634 τ = (2 * I) • (toC (aux_sym_822 τ) - aux_sym_1634 τ) := by
  obtain ⟨-, aux_sym_2720, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (aux_sym_822 τ) * fromRows τ (1 : aux_sym_3628 g) = I • fromRows τ (1 : aux_sym_3628 g) := (hc _).2 rfl
  have h2 : aux_sym_1634 τ + I • 1 = fromRows τ (1 : aux_sym_3628 g) * fromCols (0 : aux_sym_3628 g) ((2 * I) • (1 : aux_sym_3628 g)) := by
    rw [fromRows_mul_fromCols, aux_sym_1634, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (aux_sym_822 τ) * (aux_sym_1634 τ + I • 1) = I • (aux_sym_1634 τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have aux_sym_5952 : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (aux_sym_822 τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (aux_sym_822 τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (aux_sym_822 τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * aux_sym_822 τ = 0 from aux_sym_2720)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← aux_sym_5952]
    exact this
  have h5 : (aux_sym_1634 τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * aux_sym_1634 τ = 0 := aux_lem_15625 hτ.1
  have h_step_16957 : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (aux_sym_822 τ) = a at *
  generalize aux_sym_1634 τ = b at *
  generalize J (Fin g) ℂ = w at *
  have aux_sym_10106 : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, aux_sym_10106, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have h_step_21241 : b * a = I • (a - b) - 1 := by
    have h_step_256 := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, h_step_16957,
      Matrix.one_mul] at h_step_256
    rw [h_step_256]
    module
  rw [aux_sym_10106, h_step_21241]
  module

def aux_sym_7622 {m n : Type} (M : complexDef_360 g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem aux_sym_7622.mul {m n k : Type} [Fintype n] {M : complexDef_360 g → Matrix m n ℂ} {N : complexDef_360 g → Matrix n k ℂ} (h : aux_sym_7622 M) (h' : aux_sym_7622 N) :
    aux_sym_7622 fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem aux_lem_17871 : aux_sym_7622 (sym : complexDef_360 g → aux_sym_3628 g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem aux_lem_18663 : aux_sym_7622 fun w : complexDef_360 g => aux_decl_677 (aux_sym_1634 (sym w)) := by
  have h : aux_sym_7622 fun w : complexDef_360 g => aux_sym_1634 (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (aux_lem_17871 i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem aux_sym_7622.aux_sym_302 {y : complexDef_360 g → aux_decl_822 g ℂ} (h : aux_sym_7622 y) (r : ℂ) :
    aux_sym_7622 fun w => (aux_sym_4596 (aux_sym_1634 (sym w)) (aux_sym_1634 (sym w)) - r • 1 : Module.End ℂ (aux_decl_822 g ℂ)) (y w) :=
  fun p q => ((aux_lem_18663.mul h p q).sub (h.mul aux_lem_18663 p q)).sub ((h p q).const_mul r)

theorem aux_lem_30421 : auxDef_6871 := by
  intro l1 aux_sym_2347 _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := aux_sym_2347 g
  set m : ℝ := (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := aux_le_lem_373 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => complexDef_143 (aux_sym_4596 (aux_sym_1634 (sym w)) (aux_sym_1634 (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : aux_sym_7622 fun _ : complexDef_360 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.aux_sym_302 (4 * I)).aux_sym_302 (2 * I)
    exact fun p q => (aux_lem_18663.mul h1 p q).sub (h1.mul aux_lem_18663 p q)
  change (aux_sym_4596 (aux_sym_822 (sym w)) (aux_sym_822 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → aux_sym_5701 B (aux_sym_822 (sym w)) →
    _ ∧ (_ → aux_sym_5701 _ ((aux_sym_4596 (aux_sym_822 (sym w)) (aux_sym_822 (sym w)) ^ 2) y))
  have hτ : sym w ∈ aux_sym_5808 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (aux_sym_822 τ) * toC (aux_sym_822 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := aux_eq_lem_10916 (aux_sym_1634 τ) (toC (aux_sym_822 τ))
  rw [aux_eq_lem_3097 l1 hτ, aux_eq_lem_551, aux_eq_lem_12910] at hb
  have hr := aux_eq_lem_4823 (aux_sym_822 τ)
  have aux_sym_9003 : ∀ B, aux_sym_5701 B (aux_sym_822 τ) → aux_sym_3631 (4 * m * B) (aux_sym_4596 (toC (aux_sym_822 τ)) (toC (aux_sym_822 τ))) := fun B h => card_lem_163 (iff_of_matrix_lem_45.2 h)
  have aux_sym_1323 := aux_eq_zero_lem_1877 _ hsq
  have aux_sym_1492 := aux_eq_zero_lem_1877 _ (aux_eq_lem_11248 τ)
  have aux_sym_6212 : ∀ B, aux_sym_5701 B (aux_sym_1634 τ) → aux_sym_3631 (4 * m * B) (aux_sym_4596 (aux_sym_1634 τ) (aux_sym_1634 τ)) := fun B h => card_lem_163 h
  generalize aux_sym_4596 (toC (aux_sym_822 τ)) (toC (aux_sym_822 τ)) = D at *
  generalize aux_sym_4596 (aux_sym_1634 τ) (aux_sym_1634 τ) = E at *
  generalize aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ) = D₀ at *
  have aux_sym_5336 := ops _ E D aux_sym_1323 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have aux_sym_5555 := ops _ D E aux_sym_1492 (by rw [← hb]; noncomm_ring)
  have aux_sym_3657 : complexDef_143 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [complexDef_143, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB aux_sym_5952 => ?_⟩
  · have z : (0 : aux_decl_822 g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [aux_sym_5336, Module.End.mul_apply, aux_sym_3657, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have aux_sym_4104 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_step_10938 := (hE τ hτ).2.1 B (by linarith) aux_sym_5952
  have h_step_22564 : aux_sym_5701 (2 * (C * B ^ 2)) (aux_sym_1634 τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : aux_sym_3628 g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (aux_lem_5066 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_step_10938 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_step_43641 : aux_sym_3631 K E := aux_sym_6212 _ h_step_22564
  have h_step_36445 : aux_sym_3631 K D := aux_sym_9003 _ (aux_lem_804 aux_sym_5952 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_step_2971 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((of_complex_lem_654 h_step_43641).mono (le_trans ?_ hK1)) μ _ (iff_of_matrix_lem_45.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_step_2971 (by nlinarith)
  · have aux_sym_2337 := ((of_complex_lem_654 h_step_36445).mul ((aux_lem_6275.smul r₀).add (h_step_43641.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_step_2971) hK1)
    have h1 := aux_sym_2337 μ _ hF p q
    rw [← Module.End.mul_apply, ← aux_sym_5555, aux_sym_3657] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end aux_sym_9078.aux_sym_6091.aux_sym_6404
