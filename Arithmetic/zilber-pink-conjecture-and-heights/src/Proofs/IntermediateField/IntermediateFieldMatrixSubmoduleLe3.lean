import Proofs.IntermediateField.IntermediateFieldMatrixTraceDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe12
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 aux_sym_9078.aux_sym_7320.T IntermediateField
open W (aux_sym_1830 AuxNs173)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : aux_sym_3628 g} {V : Fin m → AuxNs196 g ℤ}
theorem aux_le_lem_9580 (g : ℕ) {c : ℝ} (hc : 0 < c) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_9554 c)) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (C : ℕ) => ∀ (τ : aux_sym_3628 g) (A : AuxNs196 g ℤ) (N : ℕ), AuxNs143 c τ → aux_sym_345 A ∈ aux_sym_8038 τ → aux_decl_777 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 (aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_180 (le_refl (g + g)))
  obtain ⟨c', hc', aux_sym_9858⟩ := aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_9858 g c hc
  obtain ⟨C, aux_sym_4813⟩ := aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_4813 (aux_sym_6975 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, aux_sym_7167, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 τ r.1
  replace aux_sym_7167 : _ = _ := aux_sym_7167
  have aux_sym_10170 : matrixDef_73 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have aux_sym_4775 := J_squared (Fin g) ℝ
  have ad : ∀ A : AuxNs196 g ℤ, matrixDef_73 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixDef_73 A)ᵀ * J _ ℝ) := fun A => by
    rw [← aux_sym_10170, show (matrixDef_73 A)ᵀ = matrixDef_73 Aᵀ from rfl, ← aux_eq_lem_13430, ← aux_eq_lem_13430]
    exact Matrix.map_neg _ (by simp) _
  have aux_sym_5336 : ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ aux_sym_8038 τ → aux_sym_345 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ aux_sym_8038 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [aux_eq_lem_6066, transpose_mul, transpose_mul] at this
    change _ = _
    rw [aux_eq_lem_6066, ad]
    have h_step_51152 : J (Fin g) ℝ * (aux_sym_822 τ)ᵀ + aux_sym_822 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (aux_sym_822 τ)ᵀ * aux_sym_4775 + aux_sym_4775 * aux_sym_822 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * aux_sym_7167 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixDef_73 A)ᵀ * aux_sym_7167 - h_step_51152 * (matrixDef_73 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have aux_sym_5555 : ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ aux_sym_8038 τ → (aux_sym_9137 τ)⁻¹ * (matrixDef_73 A)ᵀ * aux_sym_9137 τ = matrixDef_73 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := aux_sym_5336 A h
    rw [aux_eq_lem_6066] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixDef_73 (-_)) aux_sym_4350.det_pos.ne'.isUnit, aux_sym_9137, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -aux_sym_4775 * (matrixDef_73 A)ᵀ * J (Fin g) ℝ * aux_sym_822 τ
  refine (aux_sym_4813 _ _ (N + 1) {A | aux_sym_345 A ∈ aux_sym_8038 τ ∧ aux_decl_777 A ≤ N} (aux_sym_9858 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨aux_sym_5336 A a1, le_of_eq_of_le ?_ a2⟩, (aux_sym_5555 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_sym_5555 A hA.1, ← aux_eq_lem_13430, ← aux_eq_lem_6066, T.trace_eq_lem_32, trace_eq_lem_29, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [aux_decl_777, aux_decl_777, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem submodule_le_lem_27 (base : aux_sym_4729.aux_sym_10314.auxDef_369) (g : ℕ) {c : ℝ} (hc : 0 < c) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_9554 c)) (aux_sym_4729.aux_sym_10314.aux_sym_326 4) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (κ : ℕ) => ∀ (τ : aux_sym_3628 g) m (V : Fin m → AuxNs196 g ℤ) (N : ℕ), AuxNs143 c τ →
    (∀ k, aux_sym_345 (V k) ∈ aux_sym_8038 τ ∧ aux_decl_777 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    aux_sym_822 τ ∈ Submodule.span ℝ (Set.range fun k => matrixDef_73 (V k)) → ∃ N', AuxStruct232 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := aux_le_lem_9580 g hc
  have io := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 (aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_180 (le_refl (g + g)))
  obtain ⟨b, Z⟩ := aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_619 (aux_sym_6975 g)
  obtain ⟨κ, H⟩ := aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5.aux_sym_4651 (aux_sym_4651 aux_lem_3471 (aux_lem_26356 aux_lem_18853 aux_lem_17026 aux_lem_3471 aux_lem_15465 aux_lem_22147 aux_lem_11003 aux_lem_3321) aux_sym_2859.Z.aux_sym_7014) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (aux_lem_29848 g).2.1
  have ad : aux_sym_7570 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (aux_eq_lem_7561 aux_lem_29848 _ _).ge ⟨a2, (s2 _).2 ((aux_lem_18853 g).1 τ r.1).2.1⟩⟩
  have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
  have aux_sym_9368 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have t2 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔰) ((N + 2) ^ b) := by
    convert (Z N aux_sym_3759).2.1 _ (aux_sym_3693 aux_lem_18853 base (aux_decl_247 aux_lem_18853) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * aux_sym_345 _ + aux_sym_345 _ * A = 0
    rw [← zero_sub, aux_eq_lem_11200, T.aux_sym_9508, show aux_sym_345 (0 : AuxNs196 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, aux_sym_2941]
  obtain ⟨N', aux_sym_8407, aux_sym_6691⟩ := (H _ τ ((aux_lem_25793 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((aux_decl_80 C 1 aux_sym_9368).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, aux_sym_8407⟩,
    aux_sym_6691.trans (T.up aux_sym_9368 (by positivity) (T.up aux_sym_9368 (by positivity) le_rfl b) κ)⟩
end aux_sym_6671.aux_sym_10278.T
