module

public import Proofs.Finset.LogFinsetCardEq2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace aux_sym_3956

def aux_sym_6097 (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => auxDef_1111 v b = auxDef_1111 v' b
def auxDef_157 {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', aux_sym_6097 ch v v' → d v e = d v' e

structure aux_sym_10109 (St E aux_sym_2821 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → aux_sym_2821 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace aux_sym_10109
variable {St AuxNs4327 E aux_sym_2821 Y aux_sym_9652 AuxStruct245 ι : Type} [Fintype E] [Fintype aux_sym_9652] [Fintype aux_sym_2821] (S : aux_sym_10109 St E aux_sym_2821 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : aux_sym_7418 :=
  ∑ d : Fin 4 → E → F, aux_sym_294 (auxDef_157 (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def aux_sym_1701 (Q : aux_sym_2821 → ℕ → Prop) (st : aux_sym_9652 → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def aux_sym_133 [Fintype St] (i : ℕ) (Q : aux_sym_2821 → ℕ → Prop) (x : aux_sym_9652 → Fin 4 → Y → F) : aux_sym_7418 :=
  ∑ st : aux_sym_9652 → St, aux_sym_294 (S.aux_sym_1701 Q st) * ∏ b, S.term i (st b) (x b)
def aux_sym_1923 (st : aux_sym_9652 → St) (ch : Option Bool) (p : aux_sym_9652 × E) : F := S.mask (st p.1) ch p.2
def aux_decl_19 (i : ℕ) (v : Fin 4) (st : aux_sym_9652 → St) (x : aux_sym_9652 → Y → F) (d : aux_sym_9652 × E → F) : aux_sym_7418 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma sum_eq_lem_792 (st : aux_sym_9652 → St) (ch) : wt (S.aux_sym_1923 st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma sum_prod_lem_6 (i : ℕ) (st : aux_sym_9652 → St) (x : aux_sym_9652 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → aux_sym_9652 × E → F, aux_sym_294 (auxDef_157 (S.aux_sym_1923 st) d) * ∏ v, S.aux_decl_19 i v st (x · v) (d v) := by
  simp only [term, ← sum_prod_eq_lem_34]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_eq_lem_128, prod_comm]
  refine congrArg₂ _ (aux_eq_lem_4920 ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def aux_sym_293 (enc : St → AuxNs4327) (dec : AuxNs4327 → St) : aux_sym_10109 AuxNs4327 E aux_sym_2821 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma aux_eq_lem_12330 [Fintype St] [Fintype AuxNs4327] {enc : St → AuxNs4327} {dec : AuxNs4327 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : aux_sym_9652 → Fin 4 → Y → F) : (S.aux_sym_293 enc dec).aux_sym_133 i Q x = S.aux_sym_133 i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, aux_sym_293, hb, aux_eq_zero_lem_1569]
  · simp only [aux_sym_1701, term, aux_sym_293, h, if_true]

def aux_sym_7745 (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y) (v : Fin 4) (y : AuxStruct245 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure AuxNs1374 (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, AuxNs2673 V i (aux_sym_38 fun c => S.mask c ch)
  flag : AuxNs2673 V i (aux_sym_38 S.flag)
  τ : ∀ v, AuxNs2673 V i (S.aux_sym_7745 v)

lemma aux_le_lem_4889 [Fintype AuxStruct245] [Fintype Y] (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y) {a R : ℕ} (h1 : card AuxStruct245 + card aux_sym_2821 ≤ a)
    (h2 : card AuxStruct245 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.AuxNs346 i φ → S.AuxNs1374 V i := by
  obtain ⟨φ, aux_sym_5336, aux_sym_5555⟩ := aux_le_lem_3627 (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, aux_sym_38 fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, aux_sym_38 S.flag⟩) fun v => ⟨_, S.aux_sym_7745 v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (AuxStruct245 ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (AuxStruct245 ⊕ aux_sym_2821) ≤ a)
      · exact (by simpa using h2 : card (AuxStruct245 ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (aux_eq_zero_lem_794 _ y)).trans_le (by simp)
      · exact (congrArg abs (aux_eq_zero_lem_794 _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, aux_sym_5336, fun V i h => ⟨fun ch => aux_sym_5555 V i h (.inl ch), aux_sym_5555 V i h (.inr (.inl ())),
    fun v => aux_sym_5555 V i h (.inr (.inr v))⟩⟩

section h_step_16291
variable [V : Val] {S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → aux_sym_9652 → AuxStruct245 → F}

lemma card_lem_32 (hS : S.AuxNs1374 V i) (hc : ∀ b k, aux_sym_9419 (cd · b k)) (Q : aux_sym_2821 → ℕ → Prop) :
    aux_sym_5976 (5000 * (card aux_sym_2821 + 1) * (card aux_sym_9652 + 1)) fun x => aux_sym_294 (S.aux_sym_1701 Q (cd x)) := by
  refine aux_lem_18852 (card_lem_116 hS.flag hc (card_lem_107 fun k : aux_sym_2821 => card_lem_3 (a := fun x b => x (.inr (b, k)))
    (fun b => aux_sym_9419.aux_sym_353 _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card aux_sym_9652 * card aux_sym_2821)]

lemma card_lem_162 (hS : S.AuxNs1374 V i) (hc : ∀ b k, aux_sym_9419 (cd · b k)) (v : Fin 4) {y : (ι → F) → aux_sym_9652 → Y → F}
    (hy : ∀ b k, aux_sym_9419 (y · b k)) {d : (ι → F) → aux_sym_9652 × E → F} (hd : ∀ p, aux_sym_9419 (d · p)) :
    aux_sym_5976 (card aux_sym_9652) fun x => S.aux_decl_19 i v (cd x) (y x) (d x) :=
  aux_lem_18852 (card_prod_lem_3 fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma card_lem_56 (hS : S.AuxNs1374 V i) (hc : ∀ b k, aux_sym_9419 (cd · b k)) {d : (ι → F) → Fin 4 → aux_sym_9652 × E → F}
    (hd : ∀ v p, aux_sym_9419 (d · v p)) : aux_sym_5976 (3 * card aux_sym_9652 + 51 * card (aux_sym_9652 × E)) fun x => aux_sym_294 (auxDef_157 (S.aux_sym_1923 (cd x)) (d x)) := by
  have := card_lem_107 fun ch : Option Bool => card_lem_116 (hS.mask ch) hc (card_lem_107 fun p : aux_sym_9652 × E =>
    card_lem_107 fun v : Fin 4 => card_lem_107 fun v' : Fin 4 => aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inr p)) ((hd v p).aux_sym_9758 Sum.inl)
      ((hd v' p).aux_sym_9758 Sum.inl) fun m a b => m = 1 → aux_sym_6097 ch v v' → a = b)
  refine aux_lem_33111 (aux_lem_18852 this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => aux_eq_lem_4920 ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma card_lem_37 [Fintype AuxStruct245] (hS : S.AuxNs1374 V i) (Q : aux_sym_2821 → ℕ → Prop) {y : (ι → F) → aux_sym_9652 → Fin 4 → Y → F}
    (hy : ∀ b v k, aux_sym_9419 (y · b v k)) : aux_sym_5976 (card (aux_sym_9652 × AuxStruct245) + 5000 * (card aux_sym_2821 + 2) * (card aux_sym_9652 + 1) + 55 * card (aux_sym_9652 × E))
      fun x => S.aux_sym_133 i Q (y x) := by
  let A := (ι ⊕ aux_sym_9652 × AuxStruct245) ⊕ Fin 4 × aux_sym_9652 × E
  have h1 : aux_sym_5976 _ fun x : A → F => aux_sym_294 (auxDef_157 (S.aux_sym_1923 fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.aux_decl_19 i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (card_lem_56 hS (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ _ => aux_sym_9419.aux_sym_353 _).mul (card_prod_lem_3 fun v => card_lem_162 hS (fun _ _ => aux_sym_9419.aux_sym_353 _) v
      (fun b k => (hy b v k).aux_sym_9758 fun j => (.inl (.inl j) : A)) fun _ => aux_sym_9419.aux_sym_353 _)
  have h2 := card_sum_lem_7 ((card_lem_32 (ι := ι ⊕ aux_sym_9652 × AuxStruct245) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => aux_sym_9419.aux_sym_353 _) Q).mul
    (card_sum_lem_7 h1))
  refine aux_lem_33111 (aux_lem_18852 h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [aux_sym_133, sum_prod_lem_6, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_eq_lem_59]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_eq_lem_59 (A := Fin 4)]
end h_step_16291
end aux_sym_10109
end aux_sym_3956
end
end aux_sym_4249.AuxNs385
