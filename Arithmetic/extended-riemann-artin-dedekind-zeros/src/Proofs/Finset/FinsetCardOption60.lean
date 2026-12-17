module
public import Proofs.ZMod.ZmodLogFinsetEq2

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
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma sum_prod_lem_6 (i : ℕ) (st : aux_sym_9652 → St) (x : aux_sym_9652 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → aux_sym_9652 × E → F, aux_sym_294 (auxDef_157 (S.aux_sym_1923 st) d) * ∏ v, S.aux_decl_19 i v st (x · v) (d v) := by
  let eqv : (aux_sym_9652 → Fin 4 → E → F) ≃ (Fin 4 → aux_sym_9652 × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← sum_prod_eq_lem_34 (X := fun _ : aux_sym_9652 => Fin 4 → E → F)
    (fun b d => aux_sym_294 (auxDef_157 (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, prod_eq_lem_128, Finset.prod_comm]
  congr 1
  exact aux_eq_lem_4920 ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def aux_sym_293 (enc : St → AuxNs4327) (dec : AuxNs4327 → St) : aux_sym_10109 AuxNs4327 E aux_sym_2821 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma aux_eq_lem_10542 {enc : St → AuxNs4327} {dec : AuxNs4327 → St} (i : ℕ) (c : AuxNs4327) (x : Fin 4 → Y → F) :
    (S.aux_sym_293 enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term aux_sym_293
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, aux_eq_zero_lem_1569, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma aux_eq_lem_12330 [Fintype St] [Fintype AuxNs4327] {enc : St → AuxNs4327} {dec : AuxNs4327 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : aux_sym_9652 → Fin 4 → Y → F) : (S.aux_sym_293 enc dec).aux_sym_133 i Q x = S.aux_sym_133 i Q x := by
  have hinj : Function.Injective fun st : aux_sym_9652 → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [aux_eq_lem_10542, hb, ↓reduceIte]), mul_zero]
  · simp only [aux_eq_lem_10542]
    simp only [aux_sym_1701, aux_sym_293, Function.comp_apply, h, ↓reduceIte]

def aux_sym_7745 (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y) (v : Fin 4) (y : AuxStruct245 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure AuxNs1374 (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, AuxNs2673 V i (aux_sym_38 fun c => S.mask c ch)
  flag : AuxNs2673 V i (aux_sym_38 S.flag)
  τ : ∀ v, AuxNs2673 V i (S.aux_sym_7745 v)

lemma aux_le_lem_4889 [Fintype AuxStruct245] [Fintype Y] (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y) {a R : ℕ} (h1 : card AuxStruct245 + card aux_sym_2821 ≤ a)
    (h2 : card AuxStruct245 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.AuxNs346 i φ → S.AuxNs1374 V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → aux_decl_584 :=
    Sum.elim (fun ch => { κ := AuxStruct245 ⊕ E, ψ := aux_sym_38 fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := AuxStruct245 ⊕ aux_sym_2821, ψ := aux_sym_38 S.flag }) fun v => { κ := AuxStruct245 ⊕ Y ⊕ E, ψ := S.aux_sym_7745 v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (AuxStruct245 ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (AuxStruct245 ⊕ aux_sym_2821) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (AuxStruct245 ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := aux_eq_zero_lem_794 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := aux_eq_zero_lem_794 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := aux_le_lem_3627 (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section h_step_16291
variable [V : Val] {S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → aux_sym_9652 → AuxStruct245 → F}

lemma card_lem_32 (hS : S.AuxNs1374 V i) (hc : ∀ b k, aux_sym_9419 (cd · b k)) (Q : aux_sym_2821 → ℕ → Prop) :
    aux_sym_5976 (5000 * (card aux_sym_2821 + 1) * (card aux_sym_9652 + 1)) fun x => aux_sym_294 (S.aux_sym_1701 Q (cd x)) := by
  refine aux_lem_18852 (aux_lem_33111 (card_lem_116 (s := card aux_sym_2821 * (4000 * (card aux_sym_9652 + 1))) hS.flag hc
    (card_lem_107 fun k => card_lem_3 (a := fun z b => z (.inr (b, k))) (fun b => aux_sym_9419.aux_sym_353 _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma card_lem_162 (hS : S.AuxNs1374 V i) (hc : ∀ b k, aux_sym_9419 (cd · b k)) (v : Fin 4) {y : (ι → F) → aux_sym_9652 → Y → F}
    (hy : ∀ b k, aux_sym_9419 (y · b k)) {d : (ι → F) → aux_sym_9652 × E → F} (hd : ∀ p, aux_sym_9419 (d · p)) :
    aux_sym_5976 (card aux_sym_9652) fun x => S.aux_decl_19 i v (cd x) (y x) (d x) := by
  refine aux_lem_18852 (aux_lem_33111 (card_prod_lem_3 fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma card_lem_56 (hS : S.AuxNs1374 V i) (hc : ∀ b k, aux_sym_9419 (cd · b k)) {d : (ι → F) → Fin 4 → aux_sym_9652 × E → F}
    (hd : ∀ v p, aux_sym_9419 (d · v p)) : aux_sym_5976 (3 * card aux_sym_9652 + 51 * card (aux_sym_9652 × E)) fun x => aux_sym_294 (auxDef_157 (S.aux_sym_1923 (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, aux_sym_5976 (card (aux_sym_9652 × E) + (card aux_sym_9652 + card (aux_sym_9652 × E) * (4 * (4 * 1)))) fun x =>
      aux_sym_294 (∀ (p : aux_sym_9652 × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → aux_sym_6097 ch v v' → d x v p = d x v' p) :=
    fun ch => card_lem_116 (hS.mask ch) hc (card_lem_107 fun p => card_lem_107 fun v => card_lem_107 fun v' =>
      aux_sym_8141 (aux_sym_9419.aux_sym_353 (Sum.inr p)) ((hd v p).aux_sym_9758 Sum.inl) ((hd v' p).aux_sym_9758 Sum.inl)
        fun a b c => a = 1 → aux_sym_6097 ch v v' → b = c)
  refine aux_lem_18852 (aux_lem_33111 (card_lem_107 H) fun x => aux_eq_lem_4920 ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma card_lem_37 [Fintype AuxStruct245] (hS : S.AuxNs1374 V i) (Q : aux_sym_2821 → ℕ → Prop) {y : (ι → F) → aux_sym_9652 → Fin 4 → Y → F}
    (hy : ∀ b v k, aux_sym_9419 (y · b v k)) : aux_sym_5976 (card (aux_sym_9652 × AuxStruct245) + 5000 * (card aux_sym_2821 + 2) * (card aux_sym_9652 + 1) + 55 * card (aux_sym_9652 × E))
      fun x => S.aux_sym_133 i Q (y x) := by
  have inner := (card_lem_56 hS (cd := fun (z : (ι ⊕ aux_sym_9652 × AuxStruct245) ⊕ Fin 4 × aux_sym_9652 × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => aux_sym_9419.aux_sym_353 _) (d := fun z v p => z (.inr (v, p))) fun v p => aux_sym_9419.aux_sym_353 _).mul
    (card_prod_lem_3 fun v => card_lem_162 hS (fun b k => aux_sym_9419.aux_sym_353 (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).aux_sym_9758 _)
      (d := fun z p => z (.inr (v, p))) fun p => aux_sym_9419.aux_sym_353 _)
  have top := card_sum_lem_7 ((card_lem_32 hS (cd := fun (z : ι ⊕ aux_sym_9652 × AuxStruct245 → F) b k => z (.inr (b, k))) (fun b k => aux_sym_9419.aux_sym_353 _) Q).mul
    (card_sum_lem_7 inner))
  refine aux_lem_18852 (aux_lem_33111 top fun x => ?_) ?_
  · simp only [aux_sym_133, sum_prod_lem_6]
    refine (Fintype.sum_equiv (Equiv.curry aux_sym_9652 AuxStruct245 F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (aux_sym_9652 × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end h_step_16291
end aux_sym_10109
end aux_sym_3956
end
end aux_sym_4249.AuxNs385
