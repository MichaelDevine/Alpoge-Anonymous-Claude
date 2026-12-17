module
public import Proofs.ZMod.ZmodFinsetCardEq13

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs1120
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {T η : ℕ} {AuxStruct224 Kv : Type}

abbrev optionDef_83 (η : ℕ) (Kv : Type) := (Bool × Bool × F × zmodDef η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev auxDef_8752 (η : ℕ) (AuxStruct224 Kv : Type) := zmodDef η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ optionDef_83 η Kv
abbrev optionDef_13 (η : ℕ) (AuxStruct224 : Type) := zmodDef η × (Bool ⊕ AuxStruct224) ⊕ Bool × (F × zmodDef η) × Option (Bool × Fin η)
def auxDef_11849 : optionDef_13 η AuxStruct224 → auxDef_8752 η AuxStruct224 Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def optionDef_26 (x : auxDef_8752 η AuxStruct224 Kv → F) : Fin 3 → ((F × zmodDef η) ⊕ F × zmodDef η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![auxDef_4425 (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim aux_sym_293 fun n => aux_sym_293 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    auxDef_4425 (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim aux_sym_293 fun n => aux_sym_293 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    auxDef_4425 (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim aux_sym_293 fun n => aux_sym_293 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

private lemma aux_lem_13480 {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) :
    aux_sym_9419 fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma aux_lem_21670 (q p) : aux_sym_9419 fun x : auxDef_8752 η AuxStruct224 Kv → F => optionDef_26 x q p := by
  have : Nonempty (auxDef_8752 η AuxStruct224 Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine aux_sym_2430 (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact aux_sym_9419.aux_sym_353 _
    | exact aux_sym_9419.const _
    | exact aux_lem_13480 (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.const _)
    | (cases k <;> first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const _)

variable [Fintype AuxStruct224] [Fintype Kv]

def AuxNs6153 (G : AuxStruct92 T η) (y : zmodDef T × auxDef_8752 η AuxStruct224 Kv → F) : Prop := ∀ (s : Bool) (n : F × zmodDef η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.aux_sym_76 s n.2, .inr ((s, false, n), r))

lemma card_lem_103 (G : AuxStruct92 T η) :
    aux_sym_5976 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : zmodDef T × auxDef_8752 η AuxStruct224 Kv → F => aux_sym_294 (AuxNs6153 G y) := by
  have h (j : Bool × F × zmodDef η) := aux_lem_26413
    (card_lem_107 fun k : Kv => aux_sym_8141 (aux_sym_9419.aux_sym_353 (ι := zmodDef T × auxDef_8752 η AuxStruct224 Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (aux_sym_9419.aux_sym_353 (0, .inr ((j.1, false, j.2), .inr k))) (aux_sym_9419.aux_sym_353 (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (card_lem_107 fun r : Option (Bool × Fin η) ⊕ Kv =>
      aux_sym_8141 (aux_sym_9419.aux_sym_353 (ι := zmodDef T × auxDef_8752 η AuxStruct224 Kv) (0, .inr ((j.1, true, j.2), r)))
        (aux_sym_9419.aux_sym_353 (G.aux_sym_76 j.1 j.2.2, .inr ((j.1, false, j.2), r))) (aux_sym_9419.aux_sym_353 (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (card_lem_107 h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [AuxNs6153, Prod.forall]

lemma sum_prod_eq_lem_26 (G : AuxStruct92 T η) (m : (aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) → Bool → aux_sym_5880 T η → zmodDef η) (ok : ∀ c, aux_sym_1152 c → G.AuxNs149 c (m c))
    (x : zmodDef T → zmodDef η × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : auxDef_5452 x = ∑ u : zmodDef T → optionDef_83 η Kv → F,
      (aux_sym_294 ((fun s (p : aux_sym_6671 T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.aux_sym_6388 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          aux_sym_1152 fun (j : aux_sym_5880 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, aux_sym_294 (AuxNs6153 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      prodDef_5 fun g p => optionDef_26 (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [auxDef_5452, aux_eq_lem_14350]
  simp only [prodDef_5, Fin.prod_univ_three, optionDef_26, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, aux_eq_lem_14481, prod_eq_lem_128, ← aux_eq_lem_15625, Sum.elim_inl, Sum.elim_inr]
  let c : aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F := fun j t => x j.1 (j.2, .inl t)
  let v : aux_sym_5880 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → aux_sym_6671 T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.aux_sym_6388 c (m c) s p) (aux_sym_192 (AuxStruct247 c) (G.aux_sym_2944 c (m c) s) v p)
  let u₀ : zmodDef T → optionDef_83 η Kv → F := fun g q =>
    cond q.1.2.1 (G.auxDef_9951 q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (ZmodFinsetNs5.sum_eq_lem_914 u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨h_step_41513, h_step_35170⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.aux_sym_6388 c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun h_step_41513 s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.aux_sym_76 s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.aux_sym_6388 c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (AuxStruct92.aux_iff_lem_113 h_step_35170 (ok c h_step_35170) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, h_step_35170, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, h_step_35170, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (AuxStruct92.aux_iff_lem_113 h_step_35170 (ok c h_step_35170) v fun s => aux_sym_192 (AuxStruct247 c) (G.aux_sym_2944 c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, h_step_35170⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma card_option_lem_5 (hc : cardDef_48) (AuxStruct224 Kv : Type) [Fintype AuxStruct224] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card AuxStruct224 + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    AuxNs5492 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (auxDef_5452 (T := T) (J := zmodDef η) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Fin 3) (J := (F × zmodDef η) ⊕ F × zmodDef η) (AuxStruct224 := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := aux_nonempty_lem_71 h1
  obtain ⟨m, hm, hpc⟩ := G.card_option_eq_lem_6 hc AuxStruct224 (by omega) h2
  have hy : card AuxStruct224 + T ≤ (card AuxStruct224 + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (optionDef_13 η AuxStruct224) < x := calc
    card (optionDef_13 η AuxStruct224) = 2 ^ η * (2 + card AuxStruct224 + 4 * (2 * η + 1)) := by
      simp [optionDef_13, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card AuxStruct224 + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card AuxStruct224 + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card AuxStruct224 + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card AuxStruct224 + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card AuxStruct224 + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card AuxStruct224 + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have h_step_41513 := hpc (zmodDef T × optionDef_13 η AuxStruct224) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => aux_sym_9419.aux_sym_353 _) (fun _ _ _ => aux_sym_9419.aux_sym_353 _)
  refine ⟨optionDef_83 η Kv, inferInstance, fun y : zmodDef T → auxDef_8752 η AuxStruct224 Kv → F =>
      aux_sym_294 ((fun s (p : aux_sym_6671 T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.aux_sym_6388 (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        aux_sym_1152 fun (j : aux_sym_5880 T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, aux_sym_294 (AuxNs6153 G fun p => y (g + p.1) p.2),
    fun y p => optionDef_26 y p.1 p.2, le_of_eq ?_, ?_, fun y => (AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _),
    fun _ => aux_lem_21670 _ _, fun y => sum_prod_eq_lem_26 G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((aux_sym_4497.aux_decl_189 hT (fun _ => aux_lem_18852 h_step_41513 hle) hK h4).aux_sym_9758 auxDef_11849).mul (aux_sym_4497.aux_decl_157 (aux_lem_20457 (card_lem_103 G)))

theorem card_lem_44 (hc : cardDef_48) (T N : ℕ) (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (aux_sym_5952 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card AuxStruct224 + T) ^ 8 ≤ 2 ^ T) :
    AuxNs5492 (100 * N * (card Kv + (card AuxStruct224 + T) ^ 12)) (N * (card AuxStruct224 + T) ^ 10) (100 * N * (card Kv + card AuxStruct224 + T))
      (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Fin 3) (J := Fin (16 * N)) (AuxStruct224 := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have h_step_35764 : 4 ≤ (card AuxStruct224 + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have h_step_21851 : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have h_step_29774 : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_step_35764) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 h_step_21851 h_step_29774
  set y := card AuxStruct224 + T with hy
  have h_step_4636 : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine AuxNs5492.mono (((of_card_lem_65 ?_).trans (card_option_lem_5 hc AuxStruct224 Kv hT h_step_21851 h_step_29774.le hx3 h2)).trans (of_card_lem_54 ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_step_4636 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have aux_sym_7858 : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans h_step_4636 (Nat.le_self_pow (by norm_num) _))
    have aux_sym_755 : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_step_4636 2)
      _ = N * y ^ 10 := by ring
  · have aux_sym_6595 : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have aux_sym_8197 : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end aux_sym_4249.AuxNs385.AuxNs1120
