module
public import Proofs.ZMod.ZmodFinsetCardLe13

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def AuxNs3295 (D j s : ℕ) (f : (ι → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  aux_sym_1448 s f ∧ ∀ a, AuxNs6840 j (j + 1) (f a) ∧ aux_sym_2804 D (f a) ≤ 2 ^ (2 * s)

def aux_sym_4067 (g : (ι → aux_sym_7815 l) → aux_sym_7815 l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma aux_sym_4067.aux_sym_353 (i : ι) : aux_sym_4067 fun x : ι → aux_sym_7815 l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma aux_sym_4067.opt (o : Option κ) (r : κ → ι) : aux_sym_4067 fun x : ι → aux_sym_7815 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma card_prod_le_lem_9 {D s : ℕ} {J : Type} [Fintype J] {f : J → aux_sym_7418} (h : ∀ c, aux_sym_2804 D (f c) ≤ 2 ^ (2 * s)) :
    aux_sym_2804 D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (prod_le_of_finset_lem_17 _ _).trans <| (prod_le_prod₀ (fun c _ => aux_sym_6881 _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma sum_le_of_card_lem_6 {D k m : ℕ} {B : Type} [Fintype B] {f : B → aux_sym_7418} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, aux_sym_2804 D (f b) ≤ 2 ^ m) : aux_sym_2804 D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (sum_le_of_finset_lem_74 _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma card_sum_lem_5 {J : Type} [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ c, aux_sym_5976 s (Φ c)) :
    aux_sym_5976 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, aux_sym_5976 (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => aux_lem_18076 _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (aux_lem_20789 (h c) Sum.inl)
  have hb := aux_lem_20789 (card_lem_50 J fun b => aux_sym_294 (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine aux_lem_33111 (card_sum_lem_7 (hb.mul (card_prod_lem_3 hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [aux_sym_7818 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [aux_eq_lem_2840 ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace AuxNs3295
variable {f g : (ι → aux_sym_7815 l) → aux_sym_7418}

lemma mono (h : AuxNs3295 D j s f) (hs : s ≤ s') : AuxNs3295 D j s' f :=
  ⟨aux_lem_18852 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : AuxNs3295 D j s f) (e : ∀ a, g a = f a) : AuxNs3295 D j s g :=
  ⟨aux_lem_33111 h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : AuxNs3295 D j s f) {t : (κ → aux_sym_7815 l) → ι → aux_sym_7815 l} (ht : ∀ i, aux_sym_4067 (t · i)) :
    AuxNs3295 D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y aux_sym_6129 => t (fun k p => y (k, p)) aux_sym_6129.1 aux_sym_6129.2) fun aux_sym_6129 => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht aux_sym_6129.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, aux_sym_6129.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, aux_sym_6129.2), id, fun y => by simp [hr]⟩

lemma aux_decl_100 {J : Type} [Fintype J] {f : J → (ι → aux_sym_7815 l) → aux_sym_7418} (h : ∀ c, AuxNs3295 D j s (f c)) :
    AuxNs3295 D j (card J * s) fun x => ∏ c, f c x :=
  ⟨card_prod_lem_3 fun c => (h c).1, fun a => ⟨AuxNs6840.aux_decl_100 fun c _ => ((h c).2 a).1, card_prod_le_lem_9 fun c => ((h c).2 a).2⟩⟩

lemma aux_sym_39 {B : Type} [Fintype B] {f : (ι ⊕ B → aux_sym_7815 l) → aux_sym_7418} (h : AuxNs3295 D j s f) :
    AuxNs3295 D j (card B * 2 ^ l + s) fun x => ∑ b : B → aux_sym_7815 l, f (Sum.elim x b) := by
  have hc : card (B × zmodDef l) = card B * 2 ^ l := by simp
  have hr := aux_lem_20789 h.1 fun aux_sym_6129 : (ι ⊕ B) × zmodDef l =>
    (aux_sym_6129.1.elim (fun i => .inl (i, aux_sym_6129.2)) fun b => .inr (b, aux_sym_6129.2) : ι × zmodDef l ⊕ B × zmodDef l)
  refine ⟨aux_lem_33111 (hc ▸ card_sum_lem_7 hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨AuxNs6840.aux_sym_39 fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (sum_le_of_card_lem_6 (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → aux_sym_7815 l) → aux_sym_7418} (h : ∀ c, AuxNs3295 D j s (f c)) :
    AuxNs3295 D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨card_sum_lem_5 fun c => (h c).1, fun a => ⟨AuxNs6840.aux_sym_39 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with aux_sym_5952 | aux_sym_5952
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (sum_le_of_card_lem_6 Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    AuxNs3295 D j (card J * 2 ^ l) fun x : ι → aux_sym_7815 l => aux_sym_294 (∀ c, x (a c) = x (b c)) := by
  refine ⟨aux_sym_5976.mono (card_lem_107 fun c => card_lem_107 fun p : zmodDef l => aux_sym_8141 (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => aux_eq_lem_4920 (by simp [funext_iff]), fun x => ⟨AuxNs5954.aux_sym_2 (by h_step_20072), (aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)⟩⟩

end AuxNs3295

end
end aux_sym_4249.AuxNs385.AuxNs429
