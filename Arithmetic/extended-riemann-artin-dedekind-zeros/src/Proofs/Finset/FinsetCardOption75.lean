module
public import Proofs.Finset.FinsetCardSum63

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

private lemma aux_eq_lem_15917 {act : Prop} (ha : act) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : aux_sym_293 act g b = g (aux_sym_8140 s) := by
  unfold aux_sym_293
  rw [aux_eq_lem_2840 ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma aux_eq_zero_lem_853 {act : Prop} (ha : act) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : aux_sym_293 act g b = 0 := by
  unfold aux_sym_293
  rw [aux_sym_7818, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma aux_eq_lem_6976 {act : Prop} (ha : ¬ act) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : aux_sym_293 act g b = 1 := by
  unfold aux_sym_293
  rw [aux_eq_lem_2840 ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma aux_eq_zero_lem_1883 {act : Prop} (ha : ¬ act) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : aux_sym_293 act g b = 0 := by
  unfold aux_sym_293
  rw [aux_sym_7818 fun h => h.2 ha t hb, zero_mul]

private lemma aux_eq_zero_lem_947 (act : Prop) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : aux_sym_293 act g b = 0 := by
  unfold aux_sym_293
  rw [aux_sym_7818, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma aux_eq_zero_lem_2149 (act : Prop) (g : optionDef_97 → aux_sym_7418) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : aux_sym_293 act g b = 0 := by
  exact aux_eq_zero_lem_947 act g (by simp) h0 h1

lemma sum_eq_lem_485 (act : Prop) (g : optionDef_97 → aux_sym_7418) (s : optionDef_97) : (if act then g s else aux_sym_294 (s = none)) =
    ∑ b : Bool ⊕ Unit → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * aux_sym_293 act g b := by
  rw [sum_eq_lem_922]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (aux_sym_294 (∀ c, u c = aux_sym_294 (s = some c)) : aux_sym_7418) = aux_sym_294 (u = fun c => aux_sym_294 (s = some c))
    from fun u => aux_eq_lem_4920 funext_iff.symm, ← mul_sum, sum_eq_lem_921]
  have aux_sym_3145 : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ aux_sym_3145 fun v aux_sym_6589 => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact aux_sym_6589.1 (funext fun u => by cases u; exact h)
    · exact aux_sym_6589.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [aux_eq_zero_lem_853 ha g (by rintro ((_ | _) | _) <;> simp [aux_sym_294]),
      aux_eq_lem_15917 ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [aux_sym_294]), zero_add]
    simp [ha, aux_sym_8140]
  · rw [aux_eq_lem_15917 ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [aux_sym_294]),
      aux_eq_zero_lem_947 act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [aux_sym_294]) (by simp), add_zero]
    simp [ha, aux_sym_8140]
  · rw [aux_eq_lem_6976 ha g (by rintro ((_ | _) | _) <;> simp [aux_sym_294]),
      aux_eq_zero_lem_1883 ha g (.inr ()) (by simp), add_zero]
    simp [ha, aux_sym_294]
  · rw [aux_eq_zero_lem_1883 ha g (.inl c) (by simp [aux_sym_294]), aux_eq_zero_lem_1883 ha g (.inl c) (by simp [aux_sym_294]), add_zero]
    simp [ha, aux_sym_294]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : AuxNs4427}

abbrev aux_sym_9017 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def cardDef_69 (β ld r : ℕ) (b : aux_sym_9017 z H → F) (i : aux_sym_9017 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then auxDef_6900 (card H) β ld (aux_sym_8140 i.2) else 0
def aux_sym_8943 (r : ℕ) (b : aux_sym_9017 z H → F) : ℕ := aux_sym_5 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma aux_le_lem_7082 : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma aux_lem_16043 (T : Type) [Fintype T] : aux_sym_5 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold aux_sym_5
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact aux_le_lem_7082

lemma aux_le_lem_6891 (b : aux_sym_9017 z H → F) : aux_sym_8943 r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((aux_lem_16043 (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma aux_le_lem_3181 (b : aux_sym_9017 z H → F) :
    ∑ i, cardDef_69 β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * aux_sym_8943 r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, cardDef_69 β ld r b (j, .inl c) = 2 * β * card H * aux_sym_8943 r b := by
    rw [← Fintype.sum_prod_type', aux_sym_8943, aux_sym_5, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold cardDef_69
    split_ifs <;> simp [aux_sym_8140, auxDef_6900]
  have hB : ∑ j : Fin z × H, cardDef_69 β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold cardDef_69; split_ifs <;> simp_all [aux_sym_8140, auxDef_6900]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact aux_le_lem_7082
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma card_sum_le_lem_22 (b : aux_sym_9017 z H → F) : ∑ i, cardDef_69 β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := aux_le_lem_3181 b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact aux_le_lem_6891 b
    _ = _ := by ring

def aux_decl_391 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma aux_eq_lem_2567 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, auxDef_5585 fl (aux_decl_391 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [auxDef_5585, aux_decl_391]⟩

def cardSumProdDef (fl : G → Equiv.Perm H) (A : aux_sym_8605 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : optionDef_97) : aux_sym_7418 :=
  ∑ θ : H × G → Fin (auxDef_6900 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (aux_decl_391 fl v q.1) q.2)

def aux_sym_8494 (r : ℕ) (b : aux_sym_9017 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : aux_sym_9017 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ auxDef_10814 fun t => b (j, t)

lemma card_le_lem_166 (b : aux_sym_9017 z H → F) : aux_sym_5 (aux_sym_8494 r b) ≤ 1 + r * card H := by
  unfold aux_sym_5
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if aux_sym_8494 r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact aux_le_lem_7082
  have h1 : (if aux_sym_8494 r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma aux_lem_6907 (b : aux_sym_9017 z H → F) : (∀ i, ¬ aux_sym_8494 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → auxDef_10814 fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [aux_sym_8494, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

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
  obtain ⟨h1, h2, h3⟩ := aux_sym_2508.guard (card_sum_lt_lem_2 (aux_decl_391 fl) (aux_eq_lem_2567 fl) (fun i : aux_sym_9017 z H => i.1.1 < r ∧ b i = 1)
    (fun i => auxDef_6900 (card H) β ld (aux_sym_8140 i.2)) (fun i v w => A i.1.2 (aux_sym_8140 i.2) v fun l => w (l.map (aux_sym_1945 v i.1) id))
    (fun i v => AuxNs4427.comp (hA _ _ v) _) (wd := cardDef_69 β ld r b) (fun i => by unfold cardDef_69; split_ifs <;> rfl) rfl hz) (aux_sym_8494 r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := card_sum_le_lem_22 (β := β) (ld := ld) (r := r) b
    have e2 : aux_sym_5 (fun i : aux_sym_9017 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((aux_lem_16043 (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold aux_sym_5
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have aux_sym_7858 := card_le_lem_166 (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [aux_sym_293, prod_mul_distrib, prod_eq_lem_128]
    rw [← aux_lem_6907, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold cardSumProdDef
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
