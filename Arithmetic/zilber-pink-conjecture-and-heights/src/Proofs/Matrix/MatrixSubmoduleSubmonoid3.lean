import Proofs.Matrix.MatrixDetSubmoduleLe15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (aux_sym_3583 n K)) (H : aux_sym_3583 n K)
variable {c V H}
end
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (c g k : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_711 c g k)) i := aux_lem_24381 (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [auxDef_711, Function.iterate_succ_apply', ← auxDef_711, auxDef_8538, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem aux_lem_29126 [aux_sym_4729.T.Sc] (hG : aux_sym_6671.aux_sym_6929.T.auxDef_9884) (hE : aux_sym_6671.aux_sym_6929.T.auxDef_9297) : aux_sym_6671.aux_sym_6929.T.auxDef_14023 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  obtain ⟨aux_sym_1549, hCE⟩ := hE c
  refine ⟨max (1 + aux_sym_7491 + auxDef_711 c aux_sym_7491 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_step_6258 V h r hz hh hV h_step_12512 h0 hr
  have hb := aux_le_lem_8817 L v h_step_6258
  have hz' := aux_lem_18057 L hz
  have aux_sym_8532 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [aux_sym_6671.L.aux_eq_lem_14178, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_step_12512 x hx)
  have h_step_26577 := h_step_48981 n L K v b h_step_6258 (-h) hz' (aux_lem_16629 v hh)
  obtain ⟨h_step_38913, -, -⟩ := hCE n L K v b h_step_6258
  refine ⟨fun m hm h_step_37784 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, aux_sym_4074, h_step_49251⟩ := list_prod_eq_of_submodule_lem L v h_step_6258 hV hz' aux_sym_8532 h_step_26577 h0 hr hm h_step_37784
    exact ⟨s.prod, ⟨s, hs1.le, rfl, of_submodule_list_lem L v aux_sym_4074
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_step_49251⟩
  obtain ⟨s, hs1, rfl, aux_sym_4074⟩ := hu
  have h_step_4906 : listDef_43 L v V (-h) r s := aux_sym_4074
  have hinv : listDef_43 L v V (-h) r (s.map (·⁻¹)).reverse := of_list_lem_18 L v h_step_4906
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨prod_mem_of_list_lem_2 L v h_step_4906, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => prod_mem_of_list_lem_3 L v hz' h_step_4906 hy, ?_⟩
  · refine of_matrix_lem_312 v (prod_of_list_lem_5 L v hz' h_step_6258 h0 hr h_step_4906) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => prod_mem_of_list_lem L v hV hz' h_step_4906 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact prod_mem_of_list_lem L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : listDef_43 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ aux_sym_9965 L K :=
        (aux_sym_9965 L K).mul_mem ((aux_sym_9965 L K).inv_mem (prod_mem_of_list_lem_2 L v h_step_4906)) (prod_mem_of_list_lem_2 L v hs'')
      have hm : aux_sym_6671.L.aux_sym_10576 L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_step_38913 hmem).1).1
      refine aux_eq_lem_2267 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := prod_mem_of_list_lem_3 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact prod_mem_of_list_lem_3 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact prod_mem_of_list_lem_3 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (aux_le_lem_8250 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end aux_sym_6671.aux_sym_6929
