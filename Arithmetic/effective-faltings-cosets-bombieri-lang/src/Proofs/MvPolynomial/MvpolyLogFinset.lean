module
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe11
public import Proofs.MvPolynomial.MvpolyPolyLinearMap6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5481
open MvPolynomial AuxNs2587

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : MvpolyEvalStruct4 law V}

theorem aux_lem_31075 {α β : V → V} {D : ℕ} (hα : AuxNs4031 c α D)
    (hβ : AuxNs4031 c β D) : AuxNs4031 c (fun v => α v - β v) ((auxDef_12550 law + 2) * D) := by
  simpa using hα.aux_sym_60 hβ

theorem aux_lem_4408 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) :
    AuxNs4031 c (fun _ => 0) ((auxDef_12550 law + 2) * d) := by
  simpa using aux_lem_31075 hP hP

theorem aux_lt_lem_1330 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → AuxNs4031 c (fun v => m • P v) ((auxDef_12550 law + 2) ^ (4 * t + 1) * d) := by
  set E := auxDef_12550 law + 2
  have aux_sym_4735 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using aux_lem_4408 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_step_8017 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_step_7257 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right aux_sym_4735 (show 1 ≤ 4 * t + 1 by omega))
    have h_step_6701 : A ≤ E * A := Nat.le_mul_of_pos_left A aux_sym_4735
    have aux_sym_5406 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have aux_sym_5944 := (aux_lem_4408 hP).mono h_step_7257
    have hneg : AuxNs4031 c (fun v => -(k • P v)) (E * A) := by simpa using aux_lem_31075 aux_sym_5944 hK
    have heven : AuxNs4031 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := aux_lem_31075 (hK.mono h_step_6701) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_step_43846 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_4735 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [aux_sym_5406]; exact heven.mono h_step_43846
    · have h_step_5044 : AuxNs4031 c (fun v => -P v) (E * A) := by
        simpa using aux_lem_31075 aux_sym_5944 (hP.mono h_step_8017)
      have h := aux_lem_31075 heven (h_step_5044.mono (Nat.le_mul_of_pos_left _ aux_sym_4735))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, aux_sym_5406]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_4735 (by norm_num))

theorem aux_lem_1642 {m : ℕ} (hm : m ≠ 0) :
    AuxNs4031 c (fun v : V => m • v) ((auxDef_12550 law + 2) ^ 5 * m ^ (4 * (auxDef_12550 law + 2))) := by
  set E := auxDef_12550 law + 2
  have h := aux_lt_lem_1330 (aux_lem_22637 c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have aux_sym_5417 : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ aux_sym_5417

theorem le_of_finset_card_lem_7 {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, aux_sym_1270, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t aux_sym_1270
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem aux_ne_zero_lem_636 (c : MvpolyEvalStruct4 law V) (aux_sym_8921 : AuxNs4364) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (auxDef_12550 law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := card_lem_94 c aux_sym_8921 (W : Set V)
  set E := auxDef_12550 law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => le_of_finset_card_lem_7 fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : AuxNs4031 c α (E ^ 5 * m ^ (4 * E)) := aux_lem_1642 hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have h_step_5657 : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro aux_sym_6589
      obtain ⟨w', hw', hmw⟩ := hW m hm v aux_sym_6589
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [h_step_5657]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end AuxNs3019.AuxNs3294.AuxNs5481
