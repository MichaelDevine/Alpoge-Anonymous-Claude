module

public import Proofs.Finset.FinsetCardSum6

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

lemma aux_lem_28759 (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : aux_sym_7418) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma aux_eq_lem_3262 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : aux_sym_7418) := by
  rw [aux_lem_28759, mono, Finsupp.single_zero]; exact mul_one _
lemma aux_eq_zero_lem_1569 (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma aux_eq_lem_9469 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = aux_sym_294 p * mono i a := by
  by_cases h : p <;> simp [h, aux_eq_zero_lem_1569]

def AuxNs2673 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, aux_sym_9419 (g · k)) → aux_sym_5976 1 fun x => mono i (ψ (g x))

structure aux_decl_584 where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] aux_decl_584.fin

lemma aux_le_lem_3627 {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → aux_decl_584) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.AuxNs346 i φ → ∀ m, AuxNs2673 V i (T m).ψ := by
  obtain ⟨aux_sym_10991⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (aux_sym_10991 m) = m := ⟨_, Function.leftInverse_invFun aux_sym_10991.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine aux_lem_33111 (aux_sym_5976.aux_sym_10417 hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (aux_sym_10991 m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact aux_sym_9419.aux_lem_459 (fun _ => hg _) fun _ => aux_sym_9419.const _
    · exact aux_sym_9419.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (aux_sym_10991 m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def aux_sym_38 {AuxStruct245 E : Type} (f : (AuxStruct245 → F) → E → F) (y : AuxStruct245 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma aux_eq_zero_lem_794 {AuxStruct245 E : Type} (f : (AuxStruct245 → F) → E → F) (y : AuxStruct245 ⊕ E → F) : (aux_sym_38 f y).2 = 0 := by
  unfold aux_sym_38; split_ifs <;> rfl
lemma aux_eq_lem_14405 {AuxStruct245 E : Type} (i : ℕ) (f : (AuxStruct245 → F) → E → F) (c : AuxStruct245 → F) (a : E → F) :
    mono i (aux_sym_38 f (Sum.elim c a)) = aux_sym_294 (a = f c) :=
  (aux_eq_lem_9469 ..).trans (by rw [aux_eq_lem_3262]; exact mul_one _)

variable [V : Val] {ι AuxStruct245 E aux_sym_9652 J : Type} {s i : ℕ}

lemma card_lem_116 [Nonempty ι] [Fintype aux_sym_9652] [Fintype E] {f : (AuxStruct245 → F) → E → F} (hf : AuxNs2673 V i (aux_sym_38 f))
    {cd : (ι → F) → aux_sym_9652 → AuxStruct245 → F} (hc : ∀ b k, aux_sym_9419 (cd · b k)) {Φ : (ι ⊕ aux_sym_9652 × E → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (card (aux_sym_9652 × E) + (card aux_sym_9652 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := card_prod_lem_3 fun b : aux_sym_9652 => hf (ι ⊕ aux_sym_9652 × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).aux_sym_9758 Sum.inl, aux_sym_9419.aux_sym_353 _])
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 (h1.mul h)) (by simp)) fun x => ?_
  simp only [aux_eq_lem_14405, Sum.elim_inl, Sum.elim_inr, prod_eq_lem_128]
  rw [← sum_eq_lem_921 (fun p : aux_sym_9652 × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma card_lem_3 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) (Q : ℕ → Prop) :
    aux_sym_5976 (4000 * (card J + 1)) fun x => aux_sym_294 (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_eq_lem_179 (w := l + 1) (fun j => (ha j).aux_sym_9758 Sum.inl) fun k => aux_sym_9419.aux_sym_353 (.inr k))
    (card_lem_110 (fun k => aux_sym_9419.aux_sym_353 (.inr k)) fun o => aux_sym_294 (Q (aux_sym_8261 o)))) (fun x => aux_sym_7789 (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨aux_sym_4108 h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : aux_sym_8261 (aux_sym_7789 (l + 1) (wt (a x))) = wt (a x) := aux_sym_845 ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma card_eq_lem_204 [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, aux_sym_9419 (act · j)) (aux_sym_6589 : ∀ j, aux_sym_9419 (val · j))
    (ho : ∀ j, aux_sym_9419 (out · j)) : aux_sym_5976 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      aux_sym_294 (∀ o, out x o = aux_decl_384 (act x · = 1) (val x) (ε o)) := by
  refine aux_lem_33111 (aux_lem_18852 (aux_lem_24055 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => aux_sym_6589 j) fun j _ => ho _) ?_) fun x => aux_eq_lem_4920 ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, aux_sym_3300, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma aux_eq_zero_lem_1005 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : aux_decl_384 (a · = 1) v n = 0 :=
  @aux_eq_zero_lem_2060 Val.aux_sym_209 _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma aux_iff_lem_973 [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, aux_decl_384 (a · = 1) v (ε o) = aux_decl_384 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@aux_eq_lem_9633 Val.aux_sym_209 _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨aux_sym_332 (a · = 1) j, (@aux_lt_lem_1161 Val.aux_sym_209 _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @aux_eq_lem_5703 Val.aux_sym_209 _ _ _ _ (a · = 1) _ _ hj] using this

end aux_sym_3956
end
end aux_sym_4249.AuxNs385
