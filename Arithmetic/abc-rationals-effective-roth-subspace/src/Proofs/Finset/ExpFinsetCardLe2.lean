import Proofs.NumberField.NumberFieldMvpolyPoly113
import Proofs.Finset.ExpFinsetCardLe3

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs2810
open _root_.aux_sym_4157
open Fintype (card)

theorem aux_le_lem_234 (h x : ℕ) : aux_sym_8097 h x + 1 ≤ aux_sym_8097 h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ aux_sym_8097 h x + 1 ≤ 2 ^ aux_sym_8097 h (x + 1)
    calc 2 ^ aux_sym_8097 h x + 1 ≤ 2 ^ (aux_sym_8097 h x + 1) := by
          rw [pow_succ]; have : 1 ≤ 2 ^ aux_sym_8097 h x := Nat.one_le_two_pow; omega
      _ ≤ 2 ^ aux_sym_8097 h (x + 1) := Nat.pow_le_pow_right two_pos ih

theorem aux_lem_28060 {h x y : ℕ} (hxy : x ≤ y) : aux_sym_8097 h x ≤ aux_sym_8097 h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem aux_le_lem_8264 (h k x : ℕ) : aux_sym_8097 h x ≤ aux_sym_8097 (h + k) x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc]
    show aux_sym_8097 (h + k) x ≤ 2 ^ aux_sym_8097 (h + k) x
    exact (@Nat.lt_two_pow_self (aux_sym_8097 (h + k) x)).le

theorem aux_le_lem_9269 (h x : ℕ) : aux_sym_8097 (h + 2) x ^ 2 ≤ aux_sym_8097 (h + 2) (x + 1) := by
  show (2 ^ 2 ^ aux_sym_8097 h x) ^ 2 ≤ 2 ^ 2 ^ aux_sym_8097 h (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc 2 ^ aux_sym_8097 h x * 2 = 2 ^ (aux_sym_8097 h x + 1) := (pow_succ 2 _).symm
    _ ≤ 2 ^ aux_sym_8097 h (x + 1) := Nat.pow_le_pow_right two_pos (aux_le_lem_234 h x)

theorem aux_le_lem_1569 {G : ℕ} (hG : 3 ≤ G) : 2 * G + 1 ≤ 2 ^ G := by
  induction G, hG using Nat.le_induction with
  | base => norm_num
  | succ G _ ih => rw [pow_succ]; omega

theorem aux_le_lem_7061 {a k F : ℕ} (hk : k + 1 + 1 ≤ F) (ha : 8 * a ^ 2 ≤ 2 ^ F)
    (hF : 2 * F * F ≤ 2 ^ F) :
    (4 * (2 * a ^ 2) * (2 ^ F + 2) ^ (k + 1) + 2) ^ 2 ^ F ≤ 2 ^ (2 ^ F * 2 ^ F) := by
  have aux_sym_4641 : F < 2 ^ F := @Nat.lt_two_pow_self F
  have h2 : 2 ^ (F + 1) = 2 ^ F * 2 := pow_succ 2 F
  generalize 2 ^ F = E at ha hF aux_sym_4641 h2 ⊢
  have aux_sym_2947 : E + 2 ≤ 2 ^ (F + 1) := by omega
  have hP : 1 ≤ (E + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hm : 4 * (2 * a ^ 2) * (E + 2) ^ (k + 1) + 2 ≤ (2 ^ (F + 1)) ^ (k + 1 + 1) := by
    calc 4 * (2 * a ^ 2) * (E + 2) ^ (k + 1) + 2 ≤ (E + 2) ^ (k + 1) * (E + 2) := by
          nlinarith [Nat.mul_le_mul_right ((E + 2) ^ (k + 1)) ha]
      _ = (E + 2) ^ (k + 1 + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ (F + 1)) ^ (k + 1 + 1) := Nat.pow_le_pow_left aux_sym_2947 _
  have aux_sym_4200 : (F + 1) * (k + 1 + 1) * E ≤ E * E := by
    apply Nat.mul_le_mul_right
    nlinarith [Nat.mul_le_mul_left (F + 1) hk]
  calc (4 * (2 * a ^ 2) * (E + 2) ^ (k + 1) + 2) ^ E ≤ ((2 ^ (F + 1)) ^ (k + 1 + 1)) ^ E :=
        Nat.pow_le_pow_left hm _
    _ = 2 ^ ((F + 1) * (k + 1 + 1) * E) := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ ≤ 2 ^ (E * E) := Nat.pow_le_pow_right two_pos aux_sym_4200

theorem aux_le_lem_6819 {a : ℕ} (ha : 1 ≤ a) :
    (4 * (2 * a ^ 2) * (aux_sym_9341 (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1) + 2) ^ aux_sym_9341
      (243 * a ^ 3 + 2) ≤ aux_sym_8097 4 (10 ^ 7 * a ^ 6) := by
  have hx1 : 100 * (243 * a ^ 3 + 2 + 1) ^ 2 + 1 ≤ 10 ^ 7 * a ^ 6 := by
    have h3 : 1 ≤ a ^ 3 := Nat.one_le_pow _ _ ha
    have aux_sym_10106 : a ^ 6 = a ^ 3 * a ^ 3 := by ring
    rw [aux_sym_10106]
    nlinarith [Nat.mul_le_mul h3 h3, Nat.mul_le_mul_left (a ^ 3) h3]
  have hx2 : 40 * a ^ 2 + 1 + 1 ≤ 100 * (243 * a ^ 3 + 2 + 1) ^ 2 := by
    have h23 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha (by norm_num)
    nlinarith
  have h_step_23563 : 8 * a ^ 2 ≤ 100 * (243 * a ^ 3 + 2 + 1) ^ 2 := by omega
  show (4 * (2 * a ^ 2) * (aux_sym_8097 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2) + 2) ^ (40 * a ^ 2 + 1) + 2) ^
      aux_sym_8097 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2) ≤ aux_sym_8097 4 (10 ^ 7 * a ^ 6)
  have hsq : aux_sym_8097 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2) ^ 2 ≤
      aux_sym_8097 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2 + 1) :=
    aux_le_lem_9269 1 _
  have hmono : aux_sym_8097 4 (100 * (243 * a ^ 3 + 2 + 1) ^ 2 + 1) ≤ aux_sym_8097 4 (10 ^ 7 * a ^ 6) :=
      aux_lem_28060 hx1
  generalize 100 * (243 * a ^ 3 + 2 + 1) ^ 2 = x at hx2 h_step_23563 hsq hmono ⊢
  have hG : x < aux_sym_8097 1 x := @Nat.lt_two_pow_self x
  have hF : aux_sym_8097 1 x < aux_sym_8097 2 x := @Nat.lt_two_pow_self (aux_sym_8097 1 x)
  have aux_sym_3652 : aux_sym_8097 2 x < 2 ^ aux_sym_8097 2 x := @Nat.lt_two_pow_self (aux_sym_8097 2 x)
  have h_step_36822 : 2 * aux_sym_8097 2 x * aux_sym_8097 2 x ≤ 2 ^ aux_sym_8097 2 x := by
    show 2 * 2 ^ aux_sym_8097 1 x * 2 ^ aux_sym_8097 1 x ≤ 2 ^ 2 ^ aux_sym_8097 1 x
    calc 2 * 2 ^ aux_sym_8097 1 x * 2 ^ aux_sym_8097 1 x = 2 ^ (2 * aux_sym_8097 1 x + 1) := by ring
      _ ≤ 2 ^ 2 ^ aux_sym_8097 1 x := Nat.pow_le_pow_right two_pos (aux_le_lem_1569            (by omega))
  have key := aux_le_lem_7061 (a := a) (k := 40 * a ^ 2) (F := aux_sym_8097 2 x) (by omega) (by omega) h_step_36822
  calc _ ≤ 2 ^ (aux_sym_8097 3 x * aux_sym_8097 3 x) := key
    _ = 2 ^ (aux_sym_8097 3 x ^ 2) := by rw [sq]
    _ ≤ 2 ^ aux_sym_8097 3 (x + 1) := Nat.pow_le_pow_right two_pos hsq
    _ = aux_sym_8097 4 (x + 1) := rfl
    _ ≤ aux_sym_8097 4 (10 ^ 7 * a ^ 6) := hmono

theorem aux_le_lem_4504 {a : ℕ} (ha : 1 ≤ a) :
    (2 * a).factorial * (16 * 2 ^ a * a) * (4 * a) ^ 2 ≤ aux_sym_8097 4 (10 ^ 7 * a ^ 6) := by
  have hf : (2 * a).factorial ≤ 2 ^ (4 * a ^ 2) := by
    calc (2 * a).factorial ≤ (2 * a) ^ (2 * a) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (2 * a)) ^ (2 * a) := Nat.pow_le_pow_left (@Nat.lt_two_pow_self (2 * a)).le _
      _ = 2 ^ (4 * a ^ 2) := by ring
  have hA : a ≤ 2 ^ a := (@Nat.lt_two_pow_self a).le
  have h_step_17156 : 16 * 2 ^ a * a ≤ 2 ^ (2 * a + 4) := by
    calc 16 * 2 ^ a * a ≤ 16 * 2 ^ a * 2 ^ a := Nat.mul_le_mul_left _ hA
      _ = 2 ^ (2 * a + 4) := by ring
  have h4 : (4 * a) ^ 2 ≤ 2 ^ (2 * a + 4) := by
    calc (4 * a) ^ 2 ≤ (4 * 2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (2 * a + 4) := by ring
  have aux_sym_4200 : 4 * a ^ 2 + (2 * a + 4) + (2 * a + 4) ≤ 10 ^ 7 * a ^ 6 := by
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    have aux_sym_10106 : a ^ 2 ≤ a ^ 6 := Nat.pow_le_pow_right ha (by norm_num)
    omega
  calc (2 * a).factorial * (16 * 2 ^ a * a) * (4 * a) ^ 2
      ≤ 2 ^ (4 * a ^ 2) * 2 ^ (2 * a + 4) * 2 ^ (2 * a + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul hf h_step_17156) h4
    _ = 2 ^ (4 * a ^ 2 + (2 * a + 4) + (2 * a + 4)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (10 ^ 7 * a ^ 6) := Nat.pow_le_pow_right two_pos aux_sym_4200
    _ = aux_sym_8097 1 (10 ^ 7 * a ^ 6) := rfl
    _ ≤ aux_sym_8097 (1 + 3) (10 ^ 7 * a ^ 6) := aux_le_lem_8264 1 3 _

theorem aux_le_lem_100 {a s p : ℕ} {J B C : ℝ} (ha : 1 ≤ a) (hs : s ≤ a) (hp : p ≤ a) (hJ1 : 1 ≤ J)
    (hK : ((2 * a).factorial : ℝ) * (16 * 2 ^ a * a) * (4 * a) ^ 2 ≤ J)
    (hB0 : 0 ≤ B) (hB : B ≤ Real.exp (J / (2 * a ^ 2))) (aux_sym_9176 : 0 ≤ C)
    (hC : C ≤ ((4 * 2 ^ a * (a * J + 1) + 3) * Real.exp (J / (4 * a ^ 2))) ^ p) :
    B ^ s * C ≤ Real.exp (J / a) := by
  have h_step_19706 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have h_step_35628 : 0 ≤ J := by linarith
  have h1 : 1 ≤ Real.exp (J / (2 * a ^ 2)) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp (J / (4 * a ^ 2)) := Real.one_le_exp (by positivity)
  have hu : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have haJ : 1 ≤ (a : ℝ) * J := by nlinarith
  have hP : 4 * 2 ^ a * (a * J + 1) + 3 ≤ 16 * 2 ^ a * a * J := by
    have := mul_le_mul_of_nonneg_left haJ (by positivity : (0 : ℝ) ≤ 2 ^ a)
    nlinarith
  have hP0 : (0 : ℝ) ≤ 4 * 2 ^ a * (a * J + 1) + 3 := by positivity
  have hBs : B ^ s ≤ Real.exp (J / (2 * a)) := by
    calc B ^ s ≤ Real.exp (J / (2 * a ^ 2)) ^ s := pow_le_pow_left₀ hB0 hB s
      _ ≤ Real.exp (J / (2 * a ^ 2)) ^ a := pow_le_pow_right₀ h1 hs
      _ = Real.exp (J / (2 * a)) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h_step_43722 : C ≤ Real.exp (J / (4 * a)) * Real.exp (J / (4 * a)) := by
    calc C ≤ ((4 * 2 ^ a * (a * J + 1) + 3) * Real.exp (J / (4 * a ^ 2))) ^ p := hC
      _ ≤ ((4 * 2 ^ a * (a * J + 1) + 3) * Real.exp (J / (4 * a ^ 2))) ^ a :=
        pow_le_pow_right₀ (by nlinarith) hp
      _ = (4 * 2 ^ a * (a * J + 1) + 3) ^ a * Real.exp (J / (4 * a)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp
      _ ≤ (16 * 2 ^ a * a * J) ^ a * Real.exp (J / (4 * a)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hP a) (Real.exp_pos _).le
      _ ≤ Real.exp (J / (4 * a)) * Real.exp (J / (4 * a)) :=
        mul_le_mul_of_nonneg_right
          (aux_sym_2335.ExpFinsetNs2.exp_le_lem_70 (by omega) (by positivity) (by positivity) hK)
          (Real.exp_pos _).le
  calc B ^ s * C ≤ Real.exp (J / (2 * a)) * (Real.exp (J / (4 * a)) * Real.exp (J / (4 * a))) :=
        mul_le_mul hBs h_step_43722 aux_sym_9176 (Real.exp_pos _).le
    _ = Real.exp (J / a) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring

end aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs2810

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open _root_.aux_sym_4157 aux_sym_2335.AuxStruct14.AuxNs2810
open Fintype (card)

theorem aux_lem_12243 : AuxNs2810 := by
  classical
  intro h_step_1340 h_step_44210 h_step_8071 a c M σ Φ _ _ ξ J T hσ hξ hc hM h_step_19980 aux_sym_5952 hT
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h_step_41279 : card σ = 0 := by omega
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h_step_41279
    have h1 : T.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => funext fun l => isEmptyElim l
    have h_step_48525 : (T.card : ℝ) ≤ 1 := by exact_mod_cast h1
    simpa using h_step_48525
  have aux_sym_4153 : 1 ≤ a := ha
  have h_step_17580 : (((4 * (2 * a ^ 2) * (aux_sym_9341 (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1) + 2) ^
      aux_sym_9341 (243 * a ^ 3 + 2) : ℕ) : ℝ) ≤ J :=
      (Nat.cast_le.mpr (aux_le_lem_6819 aux_sym_4153)).trans aux_sym_5952
  have aux_sym_4735 : aux_sym_9341 (243 * a ^ 3 + 2) ≠ 0 := by
    have : 1 ≤ aux_sym_9341 (243 * a ^ 3 + 2) := Nat.one_le_two_pow
    omega
  have h_step_24254 : ((4 * (2 * a ^ 2) * (aux_sym_9341 (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1) : ℕ) :
      ℝ) ≤ J :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (Nat.le_self_pow aux_sym_4735 _))).trans h_step_17580
  have hK : ((2 * a).factorial : ℝ) * (16 * 2 ^ a * a) * (4 * a) ^ 2 ≤ J := by
    have h' : (((2 * a).factorial * (16 * 2 ^ a * a) * (4 * a) ^ 2 : ℕ) : ℝ) ≤ J :=
      (Nat.cast_le.mpr (aux_le_lem_4504 aux_sym_4153)).trans aux_sym_5952
    push_cast at h'
    exact h'
  have hJ1 : (1 : ℝ) ≤ J := by
    have : 1 ≤ aux_sym_8097 4 (10 ^ 7 * a ^ 6) := Nat.one_le_two_pow
    exact le_trans (by exact_mod_cast this) aux_sym_5952
  have h_step_35628 : 0 ≤ J := by linarith
  obtain ⟨C, cell, hC, h_step_42453⟩ := h_step_44210 (2 ^ a) σ Φ ξ (a * J) (J / (4 * a ^ 2)) hξ
    (mul_nonneg (Nat.cast_nonneg a) h_step_35628) (div_nonneg h_step_35628 (by positivity))
  have hC' := hC
  push_cast at hC'
  have hcell : ∀ c', (T.filter fun e => cell e = c').card ≤
      ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ := by
    intro c'
    by_contra hlt
    push Not at hlt
    have h_step_50922 : ∀ {q}, q ∈ T.filter (fun e => cell e = c') → q ∈ T ∧ cell q = c' := fun hq =>
      Finset.mem_filter.mp hq
    obtain ⟨i, hi⟩ : ∃ i, ⌊Real.exp (J / (2 * a ^ 2))⌋₊ <
        ((T.filter fun e => cell e = c').image fun p => p i).card := by
      by_contra hno
      push Not at hno
      have := aux_sym_2335.ExpFinsetNs2.card_le_of_finset_lem_15
          (T.filter fun e => cell e = c') _ hno
      omega
    have hV : ((((T.filter fun e => cell e = c').image fun p => p i).image fun z : ℤ =>
        (z : ℚ)).card) = ((T.filter fun e => cell e = c').image fun p => p i).card :=
      Finset.card_image_of_injective _ Int.cast_injective
    have hT' : Real.exp (J / ((2 * a ^ 2 : ℕ) : ℝ)) ≤
        ((((T.filter fun e => cell e = c').image fun p => p i).image fun z : ℤ => (z : ℚ)).card :
            ℝ) := by
      rw [hV]
      push_cast
      exact ((Nat.floor_lt (Real.exp_pos _).le).mp hi).le
    obtain ⟨t, htT, hnot⟩ := h_step_1340 (2 * a ^ 2) (40 * a ^ 2) (aux_sym_9341 (243 * a ^ 3 + 2)) J _
      (Nat.mul_pos two_pos (pow_pos ha 2)) h_step_24254 hT'
    have h_step_46044 : ∀ j, ∃ p ∈ T.filter (fun e => cell e = c'), ((p i : ℤ) : ℚ) = t j := by
      intro j
      obtain ⟨z, hz, hzt⟩ := Finset.mem_image.mp (htT j)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨p, hp, hzt⟩
    choose p hpS aux_sym_2202 using h_step_46044
    obtain ⟨e₀, he₀⟩ : (T.filter fun e => cell e = c').Nonempty := Finset.card_pos.mp (by omega)
    have hex := h_step_8071 a c M (4 * (2 * a ^ 2) * (aux_sym_9341 (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1))
        σ Φ ξ i J
      (fun o => o.elim e₀ p) hσ hξ hc hM h_step_19980 h_step_17580
      (fun j l => by
        rcases j with _ | j
        · exact (hT e₀ (h_step_50922 he₀).1).1 l
        · exact (hT (p j) (h_step_50922 (hpS j)).1).1 l)
      (fun j => by
        rcases j with _ | j
        · exact (hT e₀ (h_step_50922 he₀).1).2
        · exact (hT (p j) (h_step_50922 (hpS j)).1).2)
      (fun j => h_step_42453 (p j) e₀ (fun l =>
        ⟨(hT (p j) (h_step_50922 (hpS j)).1).1 l, (hT e₀ (h_step_50922 he₀).1).1 l⟩)
            (by rw [(h_step_50922 (hpS j)).2, (h_step_50922 he₀).2]))
    have ht : (fun j => ((p j i : ℤ) : ℚ)) = t := funext aux_sym_2202
    apply hnot
    rw [← ht]
    exact hex
  have hTcard : T.card ≤ ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ * C :=
    calc T.card ≤ ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ * (T.image cell).card :=
          Finset.card_le_mul_card_image T _ fun c' _ => hcell c'
      _ ≤ ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ * C :=
          Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ (T.image cell))
  have hTR : (T.card : ℝ) ≤ (⌊Real.exp (J / (2 * a ^ 2))⌋₊ : ℝ) ^ card σ * C := by
    exact_mod_cast hTcard
  exact hTR.trans (aux_le_lem_100 aux_sym_4153 (by omega) (by omega) hJ1 hK (Nat.cast_nonneg _)
    (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _) hC')

end aux_sym_4781.aux_sym_2335.AuxStruct14
