module

public import Proofs.Finset.FinsetCardSumLe7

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
lemma aux_sym_4067.aux_sym_353 (i : ι) : aux_sym_4067 fun x : ι → aux_sym_7815 l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma aux_sym_4067.opt (o : Option κ) (r : κ → ι) : aux_sym_4067 fun x : ι → aux_sym_7815 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma card_sum_lem_5 {J : Type} [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ c, aux_sym_5976 s (Φ c)) :
    aux_sym_5976 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have h_step_44133 := aux_lem_20789 (card_lem_50 J fun b => aux_sym_294 (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := card_prod_lem_3 fun c => aux_lem_18076 _ _ _ _ (aux_sym_9419.aux_sym_353 (Sum.inr c : ι ⊕ J)) (aux_lem_20789 (h c) Sum.inl)
  refine aux_lem_33111 (card_sum_lem_7 (h_step_44133.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra aux_sym_8036
    simpa [aux_sym_8036] using congrFun e c
  · exact mul_eq_zero_of_left (aux_sym_7818 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [aux_eq_lem_2840 ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace AuxNs3295
variable {f g : (ι → aux_sym_7815 l) → aux_sym_7418}

lemma mono (h : AuxNs3295 D j s f) (hs : s ≤ s') : AuxNs3295 D j s' f :=
  ⟨aux_lem_18852 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : AuxNs3295 D j s f) (e : ∀ a, g a = f a) : AuxNs3295 D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : AuxNs3295 D j s f) {t : (κ → aux_sym_7815 l) → ι → aux_sym_7815 l} (ht : ∀ i, aux_sym_4067 (t · i)) :
    AuxNs3295 D j s fun x => f (t x) := by
  refine ⟨aux_sym_5976.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact aux_sym_9419.const 0
  | some k => exact aux_sym_9419.aux_sym_353 (k, q.2)

lemma aux_decl_100 {J : Type} [Fintype J] {f : J → (ι → aux_sym_7815 l) → aux_sym_7418} (h : ∀ c, AuxNs3295 D j s (f c)) :
    AuxNs3295 D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨card_prod_lem_3 fun c => (h c).1, fun a => ⟨AuxNs6840.aux_decl_100 fun c _ => ((h c).2 a).1, (prod_le_of_finset_lem_17 ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => aux_sym_6881 ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma sum_le_of_card_lem_10 {J : Type} [Fintype J] {w : J → aux_sym_7418} {n : ℕ} (aux_sym_5952 : card J ≤ 2 ^ n)
    (h : ∀ c, aux_sym_2804 D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : aux_sym_2804 D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (sum_le_of_finset_lem_74 ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast aux_sym_5952
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma aux_sym_39 {B : Type} [Fintype B] {f : (ι ⊕ B → aux_sym_7815 l) → aux_sym_7418} (h : AuxNs3295 D j s f) :
    AuxNs3295 D j (card B * 2 ^ l + s) fun x => ∑ b : B → aux_sym_7815 l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨AuxNs6840.aux_sym_39 fun b _ => (h.2 _).1,
    sum_le_of_card_lem_10 (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 (B := B × zmodDef l) (aux_lem_20789 h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (zmodDef l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → aux_sym_7815 l) → aux_sym_7418} (h : ∀ c, AuxNs3295 D j s (f c)) :
    AuxNs3295 D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨card_sum_lem_5 fun c => (h c).1, fun a => ⟨AuxNs6840.aux_sym_39 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact sum_le_of_card_lem_10 Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    AuxNs3295 D j (card J * 2 ^ l) fun x : ι → aux_sym_7815 l => aux_sym_294 (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(AuxNs5954.aux_sym_294 _).aux_sym_2, (aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine aux_lem_33111 (aux_lem_18852 (card_lem_107 fun c => card_lem_107 fun p : zmodDef l => aux_sym_8141 (aux_sym_9419.aux_sym_353 (a c, p)) (aux_sym_9419.aux_sym_353 (b c, p))
    (aux_sym_9419.aux_sym_353 (a c, p)) fun u v _ => u = v) (by simp)) fun x => aux_eq_lem_4920 ?_
  simp only [funext_iff]

end AuxNs3295

end
end aux_sym_4249.AuxNs385.AuxNs429
