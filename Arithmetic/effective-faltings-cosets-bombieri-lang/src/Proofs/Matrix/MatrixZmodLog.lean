module

public import Proofs.ZMod.ZmodFinsetCardEq5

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

lemma aux_lem_21670 (q p) : aux_sym_9419 fun x : auxDef_8752 η AuxStruct224 Kv → F => optionDef_26 x q p := by
  have : Nonempty (auxDef_8752 η AuxStruct224 Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine aux_sym_2430 ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .aux_sym_353 _
    | exact .const _
    | exact aux_sym_9419.aux_lem_459 (fun _ => .aux_sym_353 _) fun _ => .const _
    | exact fun _ => .aux_sym_353 _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .aux_sym_353 _])

variable [Fintype AuxStruct224] [Fintype Kv]

def AuxNs6153 (G : AuxStruct92 T η) (y : zmodDef T × auxDef_8752 η AuxStruct224 Kv → F) : Prop := ∀ (s : Bool) (n : F × zmodDef η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.aux_sym_76 s n.2, .inr ((s, false, n), r))

lemma card_lem_103 (G : AuxStruct92 T η) :
    aux_sym_5976 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : zmodDef T × auxDef_8752 η AuxStruct224 Kv → F => aux_sym_294 (AuxNs6153 G y) := by
  refine aux_lem_18852 (card_lem_107 fun s => card_lem_107 fun n => aux_lem_26413
    (card_lem_107 fun k => aux_sym_8141 (.aux_sym_353 _) (.aux_sym_353 _) (.aux_sym_353 (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (card_lem_107 fun r => aux_sym_8141 (.aux_sym_353 _) (.aux_sym_353 _) (.aux_sym_353 (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma sum_prod_eq_lem_26 (G : AuxStruct92 T η) (m : (aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) → Bool → aux_sym_5880 T η → zmodDef η) (ok : ∀ c, aux_sym_1152 c → G.AuxNs149 c (m c))
    (x : zmodDef T → zmodDef η × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : auxDef_5452 x = ∑ u : zmodDef T → optionDef_83 η Kv → F,
      (aux_sym_294 ((fun s (p : aux_sym_6671 T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.aux_sym_6388 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          aux_sym_1152 fun (j : aux_sym_5880 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, aux_sym_294 (AuxNs6153 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      prodDef_5 fun g p => optionDef_26 (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [auxDef_5452, prodDef_5, aux_eq_lem_14350 fun p : aux_sym_5880 T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, optionDef_26, Matrix.cons_val,
    aux_eq_lem_14481, prod_eq_lem_128, aux_eq_lem_2442, AuxNs6153, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : aux_sym_5880 T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : aux_sym_5880 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → aux_sym_6671 T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.aux_sym_6388 c (m c) s p) (aux_sym_192 (AuxStruct247 c) (G.aux_sym_2944 c (m c) s) v p)
  refine (ZmodFinsetNs5.sum_eq_lem_914 (fun g p => cond p.1.2.1 (G.auxDef_9951 p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : aux_sym_1152 c => AuxStruct92.aux_iff_lem_113 h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.aux_sym_6388 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have aux_sym_7858 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [aux_sym_7858 s g n r, (w g s n r).trans (aux_sym_7858 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, aux_sym_5587⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, aux_sym_5587⟩

lemma card_option_lem_5 (hc : cardDef_48) (AuxStruct224 Kv : Type) [Fintype AuxStruct224] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card AuxStruct224 + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    AuxNs5492 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (auxDef_5452 (T := T) (J := zmodDef η) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Fin 3) (J := (F × zmodDef η) ⊕ F × zmodDef η) (AuxStruct224 := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := aux_nonempty_lem_71 h1
  obtain ⟨m, ok, hm⟩ := G.card_option_eq_lem_6 hc AuxStruct224 (by omega) h2
  have aux_sym_10171 := hm (zmodDef T × optionDef_13 η AuxStruct224) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .aux_sym_353 _) fun _ _ _ => .aux_sym_353 _
  have hx : card (optionDef_13 η AuxStruct224) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card AuxStruct224 + T ≤ (card AuxStruct224 + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card AuxStruct224 + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card AuxStruct224)]
  have aux_sym_5026 := ((aux_sym_4497.aux_decl_189 (I := Unit) hT (fun _ => aux_lem_18852 aux_sym_10171 (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).aux_sym_9758
    (auxDef_11849 (Kv := Kv))).mul (aux_sym_4497.aux_decl_157 (aux_lem_20457 (card_lem_103 (AuxStruct224 := AuxStruct224) (Kv := Kv) G)))
  refine ⟨optionDef_83 η Kv, inferInstance, _, fun y p => optionDef_26 y p.1 p.2, ?_, aux_sym_5026,
    fun y => (AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _), fun p => aux_lem_21670 _ _, sum_prod_eq_lem_26 G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem card_lem_44 (hc : cardDef_48) (T N : ℕ) (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (aux_sym_5952 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card AuxStruct224 + T) ^ 8 ≤ 2 ^ T) :
    AuxNs5492 (100 * N * (card Kv + (card AuxStruct224 + T) ^ 12)) (N * (card AuxStruct224 + T) ^ 10) (100 * N * (card Kv + card AuxStruct224 + T))
      (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Fin 3) (J := Fin (16 * N)) (AuxStruct224 := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card AuxStruct224 + T = y at h2 ⊢
  have aux_sym_2778 : 10 ^ 8 ≤ y := by omega
  have h_step_15348 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have aux_sym_7858 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have aux_sym_755 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (aux_sym_2778.trans h_step_15348)])
  have aux_sym_6595 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left aux_sym_2778 3)
      _ = _ := by ring
  have H := ((of_card_lem_65 (J' := zmodDef η) (aux_sym_5952.trans (by simpa using e1.le))).trans
    (card_option_lem_5 hc AuxStruct224 Kv hT aux_sym_7858 aux_sym_755.le (hy ▸ aux_sym_6595) h2)).trans
    (of_card_lem_54 (J' := Fin (16 * N)) (h_step_12394 := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have h_step_6074 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card AuxStruct224)]

end
end aux_sym_4249.AuxNs385.AuxNs1120
