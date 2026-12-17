module

public import Proofs.Finset.LogFinsetCard44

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
variable [Val]

lemma aux_eq_lem_3576 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, aux_sym_9419 (a · i)) → (∀ i, aux_sym_9419 (b · i)) → (∀ i, aux_sym_9419 (c · i)) → aux_sym_9419 ci →
    aux_sym_5976 (6 * n + 1) fun x => aux_sym_294 (aux_sym_8261 (c x) = aux_sym_8261 (a x) + aux_sym_8261 (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (aux_sym_8141 hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [aux_sym_4844]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => aux_sym_9419.aux_sym_353 _
    refine (((((aux_sym_8141 (v false) ((ha 0).aux_sym_9758 Sum.inl) ((hb 0).aux_sym_9758 Sum.inl)
      fun y p q => y = p + q).aux_decl_400
      (aux_sym_8141 (v false) (v true) ((ha 0).aux_sym_9758 Sum.inl) fun y z p => y = 0 → z = p)).aux_decl_400
      ((aux_sym_8141 (v false) (v true) (hi.aux_sym_9758 Sum.inl) fun y z i => y = 1 → z = i).aux_decl_400
      (aux_sym_8141 ((hc 0).aux_sym_9758 Sum.inl) (v false) (hi.aux_sym_9758 Sum.inl) fun r y i => r = y + i))).aux_decl_400
      (ih (fun i => (ha i.succ).aux_sym_9758 Sum.inl) (fun i => (hb i.succ).aux_sym_9758 Sum.inl)
        (fun i => (hc i.succ).aux_sym_9758 Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, aux_sym_8261 d = (d 0).val + 2 * aux_sym_8261 fun i => d i.succ := fun d => by
      rw [aux_sym_4844, aux_sym_4844, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (aux_sym_8261 fun i => a x i.succ) = A, (aux_sym_8261 fun i => b x i.succ) = B,
      (aux_sym_8261 fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have aux_sym_5555 : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := aux_sym_5555 p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def aux_sym_1771 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma card_eq_lem_85 {J : Type} [Fintype J] (S : J → Prop) : aux_sym_1771 S (card J) = #{j | S j} := by
  simp [aux_sym_1771]

private lemma eq_of_card_lem_30 {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    aux_sym_1771 S (t + 1) = aux_sym_1771 S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [aux_sym_1771, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma card_eq_lem_134 {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, aux_sym_9419 (act · j))
    (hr : ∀ t k, aux_sym_9419 (r · t k)) :
    aux_sym_5976 ((card J + 1) * (6 * w + 1)) fun x =>
      aux_sym_294 (∀ t, aux_sym_8261 (r x t) = aux_sym_1771 (act x · = 1) t) := by
  refine aux_lem_18852 (aux_lem_33111 (aux_lem_26413 (aux_eq_lem_3576 w (fun _ => aux_sym_9419.const 0) (fun _ => aux_sym_9419.const 0) (hr 0)
    (aux_sym_9419.const 0)) (card_lem_107 fun t : Fin (card J) => aux_eq_lem_3576 w (hr t.castSucc) (fun _ => aux_sym_9419.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => aux_eq_lem_4920 ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, aux_sym_8261 (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [aux_sym_4844]
  have aux_sym_6589 : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : aux_sym_1771 (act x · = 1) 0 = 0 := by simp [aux_sym_1771]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, eq_of_card_lem_30, Fin.val_castSucc, aux_sym_6589]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, eq_of_card_lem_30, aux_sym_6589, Fin.val_castSucc]; split_ifs <;> rfl

lemma sum_eq_lem_9 {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → aux_sym_7418) :
    ∑ u : J → V, aux_sym_294 ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [aux_sym_7818, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [aux_eq_lem_2840, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma card_sum_le_lem_13 {ι : Type} {s : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : auxDef_9346 s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : aux_sym_7418) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma card_option_le_lem_2 {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : auxDef_9346 s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : aux_sym_7418) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := card_sum_le_lem_13 h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, sum_eq_lem_922]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma aux_iff_lem_1305 {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma aux_eq_lem_3253 (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ aux_sym_4233 : (Fin 3 → F) × SignType, (if (aux_sym_294 (ρ aux_sym_4233.1 = aux_sym_4233.2) : F) = 1 then
      ((if y = aux_sym_4233.1 then aux_sym_4233.2 else 1 : SignType) : aux_sym_7418) else 1) = (ρ y : aux_sym_7418) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v aux_sym_6589 =>
      prod_eq_one fun sg _ => by simp [Ne.symm aux_sym_6589],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [aux_sym_294, Ne.symm hsg]]
  simp [aux_sym_294]

theorem aux_lem_18076 : auxDef_11876 := aux_lem_14572
theorem aux_lem_30474 : cardDef_51 := aux_lem_16536
theorem aux_lem_24055 : AuxNs118 := fun ι J Kv _ _ σ n act val out aux_sym_5952 ha aux_sym_6589 ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact aux_lem_33111 aux_lem_2250 fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have aux_sym_3644 : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have aux_sym_7472 : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have h_step_17930 : ∀ {m}, m < 2 ^ (σ + 1) → aux_sym_8261 (aux_sym_7789 (σ + 1) m) = m := aux_sym_845
  have aux_sym_3596 : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → aux_sym_7789 (σ + 1) m = aux_sym_7789 (σ + 1) m' →
      m = m' := fun h h' e => (h_step_17930 h).symm.trans ((congrArg aux_sym_8261 e).trans (h_step_17930 h'))
  have aux_sym_1735 : ∀ j, aux_sym_7789 (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg aux_sym_8261 h; rw [h_step_17930 (hl j)] at this; simp [aux_sym_4844] at this
  have aux_sym_918 := card_eq_lem_134 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).aux_sym_9758 Sum.inl) fun t k => aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inl (t, k)))
  have aux_sym_3199 := card_lem_107 fun i : Fin n => ZmodFinsetNs5.aux_iff_lem_1013 (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => aux_sym_9419.const (aux_sym_7789 (σ + 1) i k))
    (fun k => aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inl (Fin.last _, k)))) (aux_sym_9419.const 0)
    (aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inr i)))
  have aux_sym_7320 := card_lem_107 fun p : Fin n × Kv =>
    aux_sym_8141 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine aux_lem_18852 ((((aux_sym_918.aux_decl_400 aux_sym_3199).aux_decl_400 aux_sym_7320).aux_decl_400
    (aux_lem_16536 _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else aux_sym_7789 (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (aux_sym_7789 (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using aux_sym_5952) (by
        rintro (j | i) (k | k)
        exacts [aux_sym_9419.aux_sym_353 _, ((ha j).aux_sym_9758 Sum.inl).map fun a =>
          (if a = 1 then 0 else aux_sym_7789 (σ + 1) (e j + 1)) k, aux_sym_9419.const _, aux_sym_9419.const _])
      (by rintro (j | i) k; exacts [(aux_sym_6589 j k).aux_sym_9758 _, (ho i k).aux_sym_9758 _]))).elim
    (fun x => Sum.elim (fun p => aux_sym_7789 (σ + 1) (aux_sym_1771 (act x · = 1) p.1) p.2) fun i : Fin n =>
      aux_sym_294 ((i : ℕ) < aux_sym_1771 (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, aux_sym_3644]
    have cl : ∀ t, aux_sym_1771 (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have h_step_38943 : ∀ j, aux_sym_332 (act x · = 1) j = aux_sym_1771 (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => aux_sym_7789 (σ + 1) (aux_sym_1771 (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (aux_injective_lem_145 ((h1 p.1).trans (h_step_17930 (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => aux_sym_294 ((i : ℕ) < aux_sym_1771 (act x · = 1) (card J)) :=
        funext fun i => by rw [aux_iff_lem_858, h2, h1, h_step_17930 (aux_sym_7472 i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < aux_sym_1771 (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := aux_eq_lem_9502 (by rwa [card_eq_lem_85] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, h_step_38943])
        rw [← hj, aux_eq_lem_5703 (S := (act x · = 1)) hS]; exact this.symm
      · rw [aux_eq_zero_lem_2060 (by rw [← card_eq_lem_85]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => h_step_17930 (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [h_step_17930 (aux_sym_7472 i), h_step_17930 (cl _), Fin.val_last]; exact aux_iff_lem_858.1 rfl
      · rw [ho i, aux_eq_zero_lem_2060 (by rw [← card_eq_lem_85]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_3644] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := aux_sym_2180 (S := (act x · = 1)) hS hS' (aux_sym_3596 (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (aux_sym_1735 j')
        · exact absurd he.2 (aux_sym_1735 j)
        · obtain rfl := e.injective (Fin.ext (by simpa using aux_sym_3596 (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact aux_sym_1735 j he.2
        rw [ho, ← aux_sym_3596 (cl _) (aux_sym_7472 i') (by simpa [hS] using he.1), ← h_step_38943,
          aux_eq_lem_5703 (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact aux_sym_1735 j' he.2.symm
        rw [ho, aux_sym_3596 (aux_sym_7472 i) (cl _) (by simpa [hS] using he.1), ← h_step_38943,
          aux_eq_lem_5703 (S := (act x · = 1)) hS]
      · rw [Fin.ext (aux_sym_3596 (aux_sym_7472 i) (aux_sym_7472 i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem aux_lem_26045 : AuxNs93 := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨h_step_9304, hc1, aux_sym_514⟩ := aux_lem_17455 (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => aux_sym_9419.aux_sym_353 _) fun j _ => by cases j <;> exact aux_sym_9419.aux_sym_353 _
  refine ⟨_, inferInstance, _, ?_, aux_sym_8938.mono (aux_sym_8938.sum (aux_sym_8938.mul hc1 (aux_sym_8938.loc (card_prod_lem_3 fun i =>
    card_prod_lem_3 fun aux_sym_4233 : (Fin 3 → F) × SignType => aux_eq_lem_16224 (aux_sym_9419.aux_sym_353 (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, aux_sym_4233)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = aux_sym_4233.1 then aux_sym_4233.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have aux_sym_5369 : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have aux_sym_4354 : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, h_step_15869⟩ := card_option_le_lem_2 (S := zmodDef T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((zmodDef T × P) ⊕ A ↪ zmodDef (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (aux_sym_294 (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [h_step_15869]
  refine Eq.trans ?_ (sum_eq_lem_9
    (fun p : zmodDef T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : zmodDef T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : aux_sym_7418))
  rw [← sum_eq_lem_59]
  refine sum_congr rfl fun u _ => ?_
  rw [aux_sym_514 _ ?_, show ∀ f : zmodDef T × Fin (s + 1) → aux_sym_7418, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (aux_eq_lem_4920 (aux_iff_lem_1305 code
      (fun p : zmodDef T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => aux_eq_lem_3253 _ _)
  · exact fun g i => rfl
theorem aux_sym_267 : CardSumProdStruct := aux_sym_8938

end
end aux_sym_4249.AuxNs385
