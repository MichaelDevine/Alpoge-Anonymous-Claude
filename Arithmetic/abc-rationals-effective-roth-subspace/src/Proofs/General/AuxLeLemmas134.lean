import Proofs.NumberField.NumberFieldMvpolyPoly113

section

namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs6396
open AuxNs5023 _root_.aux_sym_4157

theorem aux_le_lem_234 (h x : ℕ) : aux_sym_8097 h x + 1 ≤ aux_sym_8097 h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ aux_sym_8097 h x + 1 ≤ 2 ^ aux_sym_8097 h (x + 1)
    have h₁ : 1 ≤ 2 ^ aux_sym_8097 h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (aux_sym_8097 h x + 1) ≤ 2 ^ aux_sym_8097 h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem aux_lem_28060 {h x y : ℕ} (hxy : x ≤ y) : aux_sym_8097 h x ≤ aux_sym_8097 h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem aux_le_lem_8039 (h x : ℕ) : x ≤ aux_sym_8097 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem aux_le_lem_6694 (h x : ℕ) : aux_sym_8097 (h + 2) x ^ 2 ≤ aux_sym_8097 (h + 2) (x + 1) := by
  show (2 ^ aux_sym_8097 (h + 1) x) ^ 2 ≤ 2 ^ aux_sym_8097 (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ aux_sym_8097 h x * 2 ≤ 2 ^ aux_sym_8097 h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (aux_le_lem_234 h x)

theorem aux_le_lem_3116 (g : ℕ) : auxDef_4400 (fun g => aux_sym_8097 6 (7 * (g + 4) ^ 4)) g ≤
    aux_sym_8097 6 ((g + 2) ^ 27) := by
  show aux_sym_8097 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ aux_sym_8097 6 ((g + 2) ^ 27)
  refine aux_lem_28060 ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_le_lem_4835 (g : ℕ) :
    auxDef_661 (auxDef_4400 fun g => aux_sym_8097 6 (7 * (g + 4) ^ 4)) g ≤ aux_sym_8097 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * aux_sym_8097 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ aux_sym_8097 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ aux_sym_8097 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ aux_sym_8097 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (aux_le_lem_8039 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * aux_sym_8097 6 x ≤ aux_sym_8097 6 x * aux_sym_8097 6 x := Nat.mul_le_mul_right _ hp
    _ = aux_sym_8097 (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ aux_sym_8097 (4 + 2) (x + 1) := aux_le_lem_6694 4 x
    _ ≤ aux_sym_8097 6 ((g + 2) ^ 27) := aux_lem_28060 hx

theorem aux_lem_7745 {G G' : ℕ → ℕ} (hf : ∀ g, auxDef_4400 G g ≤ G' g)
    (ht : ∀ g, auxDef_661 (auxDef_4400 G) g ≤ G' g) (core : finrankPrimeDef G) :
        aux_sym_2335.AllCountsWithInternal G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := aux_sym_2335.AuxNs239.aux_sym_1114 core
  exact ⟨fun g d hd m hm => aux_sym_2335.AuxNs239.aux_lem_14835 (h₁ g d hd m hm) subset_rfl
    (aux_sym_2335.aux_le_lem_408 (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    aux_sym_2335.AuxNs239.aux_lem_14835 (h₂ g d hd D hD) subset_rfl (aux_sym_2335.aux_le_lem_408 (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => aux_sym_2335.AuxNs239.aux_lem_14835 (h₃ g d hd X hX) subset_rfl
        (aux_sym_2335.aux_le_lem_408 (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => aux_sym_2335.AuxNs239.aux_lem_14835 (h₄ g d a hd ha X hX) subset_rfl
            (aux_sym_2335.aux_le_lem_408 (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (aux_sym_2335.aux_le_lem_408 (ht g) (abs_nonneg _) _)⟩

end aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs6396

namespace aux_sym_4781.aux_sym_2335.AuxStruct14

theorem aux_lem_5663 : AuxNs6396 :=
  AuxNs6396.aux_lem_7745 AuxNs6396.aux_le_lem_3116
      AuxNs6396.aux_le_lem_4835

end aux_sym_4781.aux_sym_2335.AuxStruct14
