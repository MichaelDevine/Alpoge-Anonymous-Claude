module

public import Proofs.Finset.FinsetCardSum11

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2204

def aux_sym_8140 : Bool ⊕ Unit → optionDef_97 := Sum.elim some fun _ => none
def auxDef_10814 (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def aux_sym_293 (act : Prop) (g : optionDef_97 → aux_sym_7418) (b : Bool ⊕ Unit → F) : aux_sym_7418 :=
  aux_sym_294 ((act → auxDef_10814 b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (aux_sym_8140 t) else 1

lemma aux_eq_zero_lem_2149 (act : Prop) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : aux_sym_293 act g b = 0 := by
  rw [aux_sym_293, aux_sym_7818, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma sum_eq_lem_485 (act : Prop) (g : optionDef_97 → aux_sym_7418) (s : optionDef_97) : (if act then g s else aux_sym_294 (s = none)) =
    ∑ b : Bool ⊕ Unit → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * aux_sym_293 act g b := by
  have two : ∀ Φ : (Unit → F) → aux_sym_7418, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_eq_lem_922]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_eq_lem_921]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [aux_sym_293, auxDef_10814, ha, aux_sym_8140, Fintype.prod_sum_type, aux_sym_1225]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : AuxNs4427}

abbrev aux_sym_9017 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def cardDef_69 (β ld r : ℕ) (b : aux_sym_9017 z H → F) (i : aux_sym_9017 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then auxDef_6900 (card H) β ld (aux_sym_8140 i.2) else 0
def aux_sym_8943 (r : ℕ) (b : aux_sym_9017 z H → F) : ℕ := aux_sym_5 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma aux_lem_16043 (T : Type) [Fintype T] : aux_sym_5 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : aux_sym_5 (fun i : Fin z => i < r) ≤ r := by simp [aux_eq_lem_13941, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [sum_eq_lem_83, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma aux_le_lem_6891 (b : aux_sym_9017 z H → F) : aux_sym_8943 r b ≤ r * card H * 2 :=
  (aux_lem_21254 fun _ h => h.1).trans ((aux_lem_16043 Bool).trans_eq (by simp))

lemma aux_le_lem_3181 (b : aux_sym_9017 z H → F) :
    ∑ i, cardDef_69 β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * aux_sym_8943 r b := by
  have e : ∑ i, cardDef_69 β ld r b i = ∑ p : (Fin z × H) × Bool, cardDef_69 β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, cardDef_69 β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((aux_lem_16043 (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [sum_eq_lem_83, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [cardDef_69]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [aux_sym_8943, sum_eq_lem_83, mul_sum]
    exact sum_congr rfl fun p _ => by simp [cardDef_69, aux_sym_8140, auxDef_6900]

lemma card_sum_le_lem_22 (b : aux_sym_9017 z H → F) : ∑ i, cardDef_69 β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (aux_le_lem_3181 b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (aux_le_lem_6891 b)) _).trans_eq (by ring))

def aux_decl_391 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma aux_eq_lem_2567 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, auxDef_5585 fl (aux_decl_391 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [auxDef_5585, aux_decl_391]⟩]

def cardSumProdDef (fl : G → Equiv.Perm H) (A : aux_sym_8605 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : optionDef_97) : aux_sym_7418 :=
  ∑ θ : H × G → Fin (auxDef_6900 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (aux_decl_391 fl v q.1) q.2)

def aux_sym_8494 (r : ℕ) (b : aux_sym_9017 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : aux_sym_9017 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ auxDef_10814 fun t => b (j, t)

lemma card_le_lem_166 (b : aux_sym_9017 z H → F) : aux_sym_5 (aux_sym_8494 r b) ≤ 1 + r * card H := by
  rw [sum_eq_lem_83, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← sum_eq_lem_83 fun j => aux_sym_8494 r b (some j)]
  refine (aux_sym_3424 (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using aux_lem_16043 (z := z) (H := H) (r := r) Unit

lemma aux_lem_6907 (b : aux_sym_9017 z H → F) : (∀ i, ¬ aux_sym_8494 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → auxDef_10814 fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, aux_sym_8494, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def optionDef_116 (fl : G → Equiv.Perm H) (A : H → aux_sym_8605 𝓦.W H G β ld) (aux_sym_1945 : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : aux_sym_9017 z H → F) (v : H) (c : aux_sym_9017 z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → aux_sym_7418 :=
  c.elim (fun i => auxDef_2657 (aux_decl_391 fl) (fun v w => A i.1.2 (aux_sym_8140 i.2) v fun l => w (l.map (aux_sym_1945 v i.1) id))
    (i.1.1 < r ∧ b i = 1) (aux_sym_90 (cardDef_69 β ld r b) i) v) fun i _ => aux_sym_294 (¬ aux_sym_8494 r b i)

lemma card_sum_lt_lem_3 [Nonempty H] (fl : G → Equiv.Perm H) (A : H → aux_sym_8605 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.aux_sym_6738 _ (A q s v))
    (aux_sym_1945 : H → Fin z × H → Bool × Fin β → Λ) (b : aux_sym_9017 z H → F) (hz : ∑ i, cardDef_69 β ld r b i ≤ z) :
    aux_sym_2508 (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (auxDef_5585 fl)
      (fun _ => ∑ i, cardDef_69 β ld r b i)
      (fun x => ∏ j : Fin z × H, aux_sym_293 (j.1 < r) (cardSumProdDef fl (A j.2) fun v t => x v (aux_sym_1945 v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, auxDef_5585 fl s.1 c = v) ∧ s.2 < ∑ i, cardDef_69 β ld r b i)
      (optionDef_116 fl A aux_sym_1945 r b) := by
  obtain ⟨h1, h2, h3⟩ := aux_sym_2508.guard (card_sum_lt_lem_2 (Λ := Λ) (aux_decl_391 fl) (aux_eq_lem_2567 fl) (fun i : aux_sym_9017 z H => i.1.1 < r ∧ b i = 1)
    (fun i => auxDef_6900 (card H) β ld (aux_sym_8140 i.2)) (fun i v w => A i.1.2 (aux_sym_8140 i.2) v fun l => w (l.map (aux_sym_1945 v i.1) id))
    (fun i v => AuxNs4427.comp (hA ..) _) (wd := cardDef_69 β ld r b) (fun i => by rw [cardDef_69]; congr) rfl hz) (aux_sym_8494 r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have aux_sym_5336 : aux_sym_5 (fun i : aux_sym_9017 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (aux_lem_21254 fun _ h => h.1).trans ((aux_lem_16043 _).trans_eq (by simp))
    have aux_sym_5555 := Nat.mul_le_mul_left (card H * card G) (card_sum_le_lem_22 (β := β) (ld := ld) (r := r) b)
    have aux_sym_3657 := card_le_lem_166 (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (aux_sym_1945 v j) id l)) = Sum.elim (fun t => x v (aux_sym_1945 v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [aux_sym_293, prod_mul_distrib, prod_eq_lem_128, aux_lem_6907, e, cardSumProdDef, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
