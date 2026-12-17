module

public import Proofs.Finset.FinsetCardOption68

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
variable {R X Λ C T aux_sym_2924 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype aux_sym_2924] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → aux_sym_7815 l) → aux_sym_7418}

lemma of_card_option_lem_5 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    aux_sym_6047 s fun κ (_ : Unit) => g (st v i κ) :=
  (AuxNs4362.aux_sym_10991 (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma of_card_option_lem (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → aux_sym_7815 l) → aux_sym_7418) → Option Λ)
    (g : ((Λ → aux_sym_7815 l) → aux_sym_7418) → Option (Option (Option T)) → F) :
    aux_sym_6047 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (AuxNs4362.aux_sym_10991 (aux_sym_9255 v c) (hst v) sl g).le hs fun _ => rfl

lemma of_card_lem_20 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    aux_sym_6047 s fun κ (_ : Unit) => aux_sym_294 (auxDef_5192 (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun w _ => aux_sym_294 (w ≠ 1)
  · exact of_card_option_lem_5 hst hs v i fun o => aux_sym_294 (o ≠ none)
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun _ _ => aux_sym_294 ((none : Option T) ≠ none)
  · exact of_card_option_lem_5 hst hs v i fun o => aux_sym_294 (o.join ≠ none)

lemma of_card_option_lem_3 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (aux_sym_6495 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : aux_sym_5898 aux_sym_1352 l (a + 1) J ⊕ U) :
    aux_sym_6047 s fun κ (_ : Unit) =>
      Sum.elim (aux_sym_7405 e cd (st v · κ) (op v · κ) cl j) (aux_sym_6495 (aux_sym_6774 (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun w _ => auxDef_12063 e cd w k
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun w _ => auxDef_4120 e cd w p
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun w => optionDef_20 e cd w p.1)
      fun w o => cl (if o = some none then none else optionDef_20 e cd w p.1) p.2
  · exact of_card_option_lem hst aux_sym_9255 hs v c (fun _ => none) fun _ _ => aux_sym_6495 none u
  iterate 2 exact of_card_option_lem_5 hst hs v i fun _ => 0
  · exact of_card_option_lem_5 hst hs v i fun _ => cl (some i) p.2
  · exact of_card_option_lem_5 hst hs v i fun o => aux_sym_6495 o.join u

lemma aux_le_lem_8727 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card aux_sym_2924 * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (aux_sym_10106 : card S + card U ≤ q) :
    card ((Σ j, AuxNs5604 aux_sym_2924 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (aux_sym_2924 × ((auxDef_9078 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ auxDef_3888 J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have h_step_36780 : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have aux_sym_5952 : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (auxDef_9078 J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (auxDef_3888 J M) ≤ card (auxDef_9078 J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : auxDef_9078 J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans h_step_36780.le)
  have h_step_18222 : card aux_sym_2924 * card (auxDef_9078 J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card aux_sym_2924) hP, Nat.mul_le_mul h3 aux_sym_5952]
  have : card aux_sym_2924 * card (auxDef_3888 J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card aux_sym_2924) hS, Nat.mul_le_mul_right q h_step_18222]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, AuxNs5604 aux_sym_2924 J M j) = card aux_sym_2924 * card (auxDef_9078 J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card aux_sym_2924), ← mul_assoc (card aux_sym_2924), ← mul_assoc (card aux_sym_2924)]
  nb

lemma of_card_option_lem_6 (hst : ∀ v i, AuxNs4362 m (2 ^ m) (st v i)) (aux_sym_9255 : ∀ v c, AuxNs4362 m (2 ^ m) (op v c))
    (aux_sym_5952 : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {aux_sym_6495 : Option T → U → F} (hd : aux_sym_6495 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card aux_sym_2924 * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (aux_sym_10106 : card (aux_sym_5898 aux_sym_1352 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h_step_21241 : 10 ^ 5 ≤ q)
    (h_step_256 : 2 * N ≤ 2 ^ σ) (h_step_42554 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    aux_sym_6047 (N * q ^ 1020) fun κ (y : aux_sym_2924 × (aux_sym_567 J M γ aux_sym_1352 l (a + 1) ⊕ auxDef_3888 J M × U)) =>
      y.2.elim (optionDef_34 e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => aux_sym_6495 (optionDef_75 γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have h_step_28835 : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_step_36780 : 2 ^ J = 2 * 2 ^ m := by rw [aux_sym_5952, pow_succ, mul_comm]
  have aux_sym_1714 : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul aux_sym_1714.le aux_sym_1714.le, Nat.mul_le_mul_right (q * q) h_step_21241])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_18955 := of_card_lem_44 (q := q ^ 10) _ _ (of_card_lem_20 hst aux_sym_9255 hs) (of_card_option_lem_3 e cd hst aux_sym_9255 hs cl aux_sym_6495)
    (AuxNs5604 aux_sym_2924 J M) hγ (by simp; omega) (fun j => by simpa using (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans h_step_28835) (by rw [Fintype.card_sum]; omega) (h7.trans h_step_28835) (h_step_21241.trans h_step_28835) h_step_256 h_step_42554
  let r : aux_sym_2924 × (aux_sym_567 J M γ aux_sym_1352 l (a + 1) ⊕ auxDef_3888 J M × U) →
      (Σ j, AuxNs5604 aux_sym_2924 J M j) × Bool × Fin (2 ^ J * γ + 1) × (aux_sym_5898 aux_sym_1352 l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (aux_sym_6047.comp h_step_18955 (aux_sym_6047.aux_decl_424 fun y => aux_sym_6047.card_lem_14 (κ := Unit) (fun _ => r y) fun w => w ())).le
    (aux_le_lem_8727 hγ h3 h5 aux_sym_10106) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, optionDef_34, optionDef_75, optionDef_52, Sum.elim_inl, Sum.elim_inr, aux_eq_lem_177 hγ _ true] <;>
    cases aux_sym_2516 γ (auxDef_5192 (st · · κ) (op · · κ)) (AuxNs5604 aux_sym_2924 J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases aux_decl_87 (auxDef_5192 (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end aux_sym_4249.AuxNs385.AuxNs5211
