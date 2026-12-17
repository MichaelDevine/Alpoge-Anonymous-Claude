module

public import Proofs.Finset.FinsetCardOption20

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5211
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {l a aux_sym_1352 : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a + 1)) (cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F)
variable {R X Λ C T aux_sym_2924 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype aux_sym_2924] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → aux_sym_7815 l) → aux_sym_7418}

lemma of_card_option_lem_5 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    aux_sym_6047 s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).aux_sym_10991 (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma of_card_option_lem (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → aux_sym_7815 l) → aux_sym_7418) → Option Λ) (g : ((Λ → aux_sym_7815 l) → aux_sym_7418) → Option (Option (Option T)) → F) :
    aux_sym_6047 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((aux_sym_9255 v c).aux_sym_10991 (hst v) sl g).le hs fun _ => rfl

lemma of_card_lem_20 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    aux_sym_6047 s fun κ (_ : Unit) => aux_sym_294 (auxDef_5192 (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun u _ => aux_sym_294 (u ≠ 1)
  · exact of_card_option_lem_5 hst hs v i fun u => aux_sym_294 (u ≠ none)
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun _ _ => aux_sym_294 ((none : Option T) ≠ none)
  · exact of_card_option_lem_5 hst hs v i fun u => aux_sym_294 (u.join ≠ none)

lemma of_card_option_lem_3 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (aux_sym_6495 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : aux_sym_5898 aux_sym_1352 l (a + 1) J ⊕ U) :
    aux_sym_6047 s fun κ (_ : Unit) => Sum.elim (aux_sym_7405 e cd (st v · κ) (op v · κ) cl j) (aux_sym_6495 (aux_sym_6774 (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun u _ => auxDef_12063 e cd u k
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun u _ => auxDef_4120 e cd u k
  · exact of_card_option_lem hst aux_sym_9255 hs v c (optionDef_20 e cd · k.1) fun u o => cl (if o = some none then none else optionDef_20 e cd u k.1) k.2
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun _ _ => aux_sym_6495 none k
  · exact of_card_option_lem_5 hst hs v i fun _ => 0
  · exact of_card_option_lem_5 hst hs v i fun _ => 0
  · exact of_card_option_lem_5 hst hs v i fun _ => cl (some i) k.2
  · exact of_card_option_lem_5 hst hs v i fun u => aux_sym_6495 u.join k

lemma aux_le_lem_8727 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card aux_sym_2924 * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (aux_sym_10106 : card S + card U ≤ q) :
    card ((Σ j, AuxNs5604 aux_sym_2924 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (aux_sym_2924 × ((auxDef_9078 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ auxDef_3888 J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h_step_9612 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card aux_sym_2924 * card (auxDef_9078 J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using aux_decl_287 (by omega)).trans
      (by simp))
  have c2 : card (auxDef_3888 J M) ≤ card (auxDef_9078 J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (aux_decl_287 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have aux_sym_10146 : card aux_sym_2924 * card (auxDef_3888 J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ aux_sym_4977 c1 (aux_le_lem_6887 le_rfl))
  have aux_sym_10046 : card (Σ j, AuxNs5604 aux_sym_2924 J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have aux_sym_4544 := le_refl (N * q ^ (10 * 100))
  have aux_sym_6327 : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have aux_sym_6317 : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card aux_sym_2924),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card aux_sym_2924), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card aux_sym_2924 * card (auxDef_9078 J M) = A, card aux_sym_2924 * card (auxDef_3888 J M) = B,
    card (Σ j, AuxNs5604 aux_sym_2924 J M j) = D at *
  nb

lemma of_card_option_lem_6 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) (aux_sym_5952 : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {aux_sym_6495 : Option T → U → F}
    (hd : aux_sym_6495 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card aux_sym_2924 * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (aux_sym_10106 : card (aux_sym_5898 aux_sym_1352 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h_step_21241 : 10 ^ 5 ≤ q)
    (h_step_256 : 2 * N ≤ 2 ^ σ) (h_step_42554 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    aux_sym_6047 (N * q ^ 1020) fun κ (y : aux_sym_2924 × (aux_sym_567 J M γ aux_sym_1352 l (a + 1) ⊕ auxDef_3888 J M × U)) =>
      y.2.elim (optionDef_34 e cd γ (st · · κ) (op · · κ) cl y.1) fun z => aux_sym_6495 (optionDef_75 γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have h_step_39042 : 2 ^ J = 2 ^ m * 2 := by rw [aux_sym_5952, pow_succ]
  have h_step_43820 : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_step_9612 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have aux_sym_5944 : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (aux_sym_2007 (by omega))
  have h_step_18955 := of_card_lem_44 (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => auxDef_5192 (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (aux_sym_7405 e cd (st v · κ) (op v · κ) cl j) (aux_sym_6495 (aux_sym_6774 (st v · κ) j)))
    (of_card_lem_20 hst aux_sym_9255 aux_sym_5944) (of_card_option_lem_3 e cd hst aux_sym_9255 aux_sym_5944 cl aux_sym_6495) (AuxNs5604 aux_sym_2924 J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card_eq_lem_36 hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h_step_256 h_step_42554
  refine (h_step_18955.comp (aux_sym_6047.aux_decl_424 fun y => aux_sym_6047.card_lem_14 (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (aux_le_lem_8727 hγ h3 h5 aux_sym_10106) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [optionDef_34, optionDef_52, Sum.elim_inl]
    cases aux_sym_2516 γ (auxDef_5192 (st · · κ) (op · · κ)) (AuxNs5604 aux_sym_2924 J M) _
    · rfl
    · simp only [Option.elim_some]
      cases aux_decl_87 (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [optionDef_75, optionDef_52, Sum.elim_inr, aux_eq_lem_177 hγ _ true]
    cases aux_sym_2516 γ (auxDef_5192 (st · · κ) (op · · κ)) (AuxNs5604 aux_sym_2924 J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases aux_decl_87 (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end aux_sym_4249.AuxNs385.AuxNs5211
