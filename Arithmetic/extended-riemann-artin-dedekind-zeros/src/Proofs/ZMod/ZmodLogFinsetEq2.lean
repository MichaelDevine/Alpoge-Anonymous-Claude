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
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma aux_eq_lem_3262 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : aux_sym_7418) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma aux_eq_zero_lem_1569 (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma aux_eq_lem_9469 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = aux_sym_294 p * mono i a := by
  by_cases hp : p <;> simp [hp, aux_eq_lem_2840, aux_sym_7818, aux_eq_zero_lem_1569]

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
  obtain ⟨aux_sym_10991⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun aux_sym_10991 fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun aux_sym_10991 fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine aux_lem_33111 (aux_sym_5976.aux_sym_10417 (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (aux_sym_10991 m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact aux_sym_9419.const 0
    | right j => simpa [Fin.append_right] using aux_sym_9419.const (ι := ι) (aux_sym_10991 m j)
  · have hd : (Function.invFun aux_sym_10991 fun j => Fin.append (Function.extend (e m) (g x) 0) (aux_sym_10991 m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun aux_sym_10991.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (aux_sym_10991 m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def aux_sym_38 {AuxStruct245 E : Type} (f : (AuxStruct245 → F) → E → F) (y : AuxStruct245 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma aux_eq_zero_lem_794 {AuxStruct245 E : Type} (f : (AuxStruct245 → F) → E → F) (y : AuxStruct245 ⊕ E → F) : (aux_sym_38 f y).2 = 0 := by
  unfold aux_sym_38; split_ifs <;> rfl
lemma aux_eq_lem_14405 {AuxStruct245 E : Type} (i : ℕ) (f : (AuxStruct245 → F) → E → F) (c : AuxStruct245 → F) (a : E → F) :
    mono i (aux_sym_38 f (Sum.elim c a)) = aux_sym_294 (a = f c) := by
  by_cases h : a = f c <;> simp [aux_sym_38, h, aux_eq_lem_2840, aux_sym_7818, aux_eq_lem_3262]

variable [V : Val] {ι AuxStruct245 E aux_sym_9652 J : Type} {s i : ℕ}

lemma card_lem_116 [Nonempty ι] [Fintype aux_sym_9652] [Fintype E] {f : (AuxStruct245 → F) → E → F} (hf : AuxNs2673 V i (aux_sym_38 f))
    {cd : (ι → F) → aux_sym_9652 → AuxStruct245 → F} (hc : ∀ b k, aux_sym_9419 (cd · b k)) {Φ : (ι ⊕ aux_sym_9652 × E → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (card (aux_sym_9652 × E) + (card aux_sym_9652 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : aux_sym_9652, aux_sym_5976 1 fun y : ι ⊕ aux_sym_9652 × E → F =>
      mono i (aux_sym_38 f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).aux_sym_9758 Sum.inl
      · simpa using aux_sym_9419.aux_sym_353 (Sum.inr (b, e) : ι ⊕ aux_sym_9652 × E))
  refine aux_sym_5976.mono (card_sum_lem_7 ((card_prod_lem_3 hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => aux_sym_294 (u = fun p : aux_sym_9652 × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (sum_eq_lem_921 (fun p : aux_sym_9652 × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_14405, prod_eq_lem_128]
  congr 1
  exact aux_eq_lem_4920 ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma card_lem_3 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) (Q : ℕ → Prop) :
    aux_sym_5976 (4000 * (card J + 1)) fun x => aux_sym_294 (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, aux_sym_9419 fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).aux_sym_9758 Sum.inl
  have hO : ∀ k : Fin (l + 1), aux_sym_9419 fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => aux_sym_9419.aux_sym_353 _
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_eq_lem_179 hA hO) (card_lem_110 hO fun z => aux_sym_294 (Q (aux_sym_8261 z))))
    (fun x => aux_sym_7789 (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨aux_sym_4108 e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [aux_sym_845 hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma card_eq_lem_204 [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, aux_sym_9419 (act · j)) (aux_sym_6589 : ∀ j, aux_sym_9419 (val · j))
    (ho : ∀ j, aux_sym_9419 (out · j)) : aux_sym_5976 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      aux_sym_294 (∀ o, out x o = aux_decl_384 (act x · = 1) (val x) (ε o)) := by
  refine aux_sym_5976.mono (aux_lem_24055 ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => aux_sym_6589 j) (fun i _ => ho _)) ?_ fun x => aux_eq_lem_4920 ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [aux_sym_3300] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [aux_sym_3300] using H (ε.symm i)

omit V in
lemma aux_eq_zero_lem_1005 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : aux_decl_384 (a · = 1) v n = 0 := by
  exact aux_eq_zero_lem_2060 (V₀ := Val.aux_sym_209) (by unfold wt at h; convert h)

omit V in
lemma aux_iff_lem_973 [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, aux_decl_384 (a · = 1) v (ε o) = aux_decl_384 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@aux_eq_lem_9633 Val.aux_sym_209 _ _ _ _ _ H]⟩
  have hr : aux_sym_332 (a · = 1) j < N :=
    lt_of_lt_of_le (aux_lt_lem_1161 (V₀ := Val.aux_sym_209) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [aux_eq_lem_5703 (V₀ := Val.aux_sym_209) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end aux_sym_3956
end
end aux_sym_4249.AuxNs385
