import Proofs.Matrix.MatrixDetFinrank28

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671
variable {n : ℕ}

def auxDef_7457 : Prop := auxDef_11364 → aux_sym_6671.auxDef_11364
def auxDef_1454 : Prop := auxDef_11364 → aux_sym_2832.subgroupDef_41 ∧ aux_sym_2832.subgroupDef_17

theorem aux_lem_27122 (L : MatrixSumStruct n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ aux_sym_8744 L 0 R k ↔ (k : R) • x = 0 := by
  simp [aux_sym_8744, aux_decl_221, ad, eq_comm]

def auxDef_10108 (L : MatrixSumStruct n) : aux_sym_2482 n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  aux_sym_5619 := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (aux_lem_27122 L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (aux_lem_27122 L ℚ 2 x).2 (by simp [this])

theorem aux_sym_8783 (L : MatrixSumStruct n) (J : Fin n → ℝ) (h : J ∈ aux_sym_6671.aux_sym_8060 L) : (fun i => -I * J i) ∈ aux_sym_8060 (auxDef_10108 L) := by
  refine ⟨J, 0, 0, ⟨(aux_lem_27122 L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v aux_sym_6589 => ?_⟩, fun s hs => ?_⟩,
    (aux_lem_27122 L ℝ 1 0).2 (by simp), (aux_lem_27122 L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (aux_lem_27122 L ℝ 1 v).1 aux_sym_6589
    simp [this]
  · have : s = 0 := by simpa using (aux_lem_27122 L ℝ 2 s).1 hs
    simp [this]
  · simp [auxDef_10108, ad]

def aux_sym_5070 : MatrixSumStruct 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem aux_eq_lem_12021 (R : Type) [CommRing R] (x y : Fin 5 → R) : ad aux_sym_5070 R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, aux_sym_5070, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem aux_eq_lem_13730 (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ aux_sym_9261 aux_sym_5070 R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (aux_sym_5070.c i * aux_sym_5070.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [aux_sym_5070, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [aux_sym_9261, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem aux_iff_lem_95 (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ aux_sym_8744 aux_sym_5070 ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [aux_sym_8744, aux_eq_lem_12021, aux_decl_221, funext_iff, Fin.forall_fin_succ]

def matrixDef_227 : aux_sym_2482 5 where
  L := aux_sym_5070
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, aux_eq_lem_12021, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  aux_sym_5619 := by
    intro x hx h0 s hs
    rw [aux_iff_lem_95] at hx hs; rw [aux_eq_lem_13730] at h0
    obtain ⟨-, -, a2, a3, aux_sym_6438⟩ := hx; obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using aux_sym_3389
    have c1 : s 1 = 0 := by simpa using aux_sym_8407
    have c2 : s 2 = 0 := by push_cast at aux_sym_6691; linarith
    have aux_sym_10146 : s 3 = 0 := by push_cast at aux_sym_5404; linarith
    simp [aux_eq_lem_12021, this, c0, c1, c2, aux_sym_10146]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, aux_sym_8744]

theorem aux_lem_23487 : AuxNs94 matrixDef_227 ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(aux_iff_lem_95 ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v aux_sym_6589 => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, aux_sym_6438⟩ := (aux_iff_lem_95 ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 aux_sym_6438
    have h : ad aux_sym_5070 ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [aux_eq_lem_12021, a2, a3]
    refine ⟨?_, fun aux_sym_8036 h0 => ?_⟩
    · show (ad aux_sym_5070 ℝ _ ^ 3) *ᵥ x = -(ad aux_sym_5070 ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (aux_sym_9261 aux_sym_5070 ℝ * (1 + (2 : ℝ) • ad aux_sym_5070 ℝ _ ^ 2)) *ᵥ x < 0
      have h_step_51736 : x 0 = 0 := by
        have : x ⬝ᵥ aux_sym_9261 aux_sym_5070 ℝ *ᵥ aux_decl_221 ℝ ![1,0,0,0,0] = 0 := h0
        rw [aux_eq_lem_13730] at this; simpa [aux_decl_221] using this
      have h1 : x 1 ≠ 0 := fun h1 => aux_sym_8036 (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        aux_eq_lem_13730, h_step_51736]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, aux_sym_6438⟩ := (aux_iff_lem_95 ℝ 1 v).1 aux_sym_6589
    simp only [Nat.cast_one, one_mul] at a0 a1 aux_sym_6438
    have h_step_54222 : v 4 = 0 := by linarith
    refine ⟨?_, fun aux_sym_8036 => ?_⟩
    · show ((4 : ℝ) • ad aux_sym_5070 ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, aux_eq_lem_12021, aux_eq_lem_12021]
      ext k; fin_cases k <;> simp [← a0, ← a1, h_step_54222] <;> ring
    · show 0 < _ ⬝ᵥ ad aux_sym_5070 ℝ v *ᵥ ad aux_sym_5070 ℝ _ *ᵥ v
      rw [aux_eq_lem_12021, aux_eq_lem_12021]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact aux_sym_8036 (by ext k; fin_cases k <;> simp [← a0, ← a1, h_step_54222, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, aux_sym_6691, aux_sym_5404, -⟩ := (aux_iff_lem_95 ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at aux_sym_6691; linarith
    have aux_sym_10146 : s 3 = 0 := by push_cast at aux_sym_5404; linarith
    show ad aux_sym_5070 ℝ _ *ᵥ s = 0
    simp [aux_eq_lem_12021, c2, aux_sym_10146]

theorem aux_nonempty_lem_74 : (aux_sym_8060 matrixDef_227).Nonempty :=
  ⟨_, _, 0, 0, aux_lem_23487, by simp [aux_sym_8744], by simp [aux_sym_8744], rfl⟩

end AuxNs1671
