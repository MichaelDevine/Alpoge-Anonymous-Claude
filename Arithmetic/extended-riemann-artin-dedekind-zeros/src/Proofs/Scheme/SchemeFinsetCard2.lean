module
public import Proofs.Finset.FinsetCardOption85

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
variable {n J z : ℕ}

def aux_sym_1319 (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev AuxStruct297 (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def auxDef_3660 (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma aux_lem_4669 {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => aux_sym_287 n ((aux_sym_1319 l).symm y), fun a => aux_sym_1319 l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [aux_sym_287]
  · simp [aux_sym_287, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [aux_sym_287, hr]
    · simp [aux_sym_287, hr, ha r hr]

def aux_sym_1127 (n p : ℕ) (ch : Option Bool) (e : AuxStruct297 n) : F := aux_sym_294 (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < auxDef_3660 n p b)
def optionDef_84 (n : ℕ) (ch : Option Bool) (e : AuxStruct297 n) : F := aux_sym_294 (ch = none ∧ ∃ k, e.1 = .inr k)

lemma aux_le_lem_4376 (p : ℕ) (b : Bool) : wt (aux_sym_1127 n p (some b)) ≤ auxDef_3660 n p b := by
  have key : ∀ e, e ∈ ({e | aux_sym_1127 n p (some b) e = 1} : Finset (AuxStruct297 n)) → e.1 = .inl b ∧ (e.2 : ℕ) < auxDef_3660 n p b := by
    intro e he; rw [mem_filter, aux_sym_1127, @aux_sym_9302 Val.aux_sym_209] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : AuxStruct297 n | aux_sym_1127 n p (some b) e = 1} ≤ #(range (auxDef_3660 n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' aux_sym_7719 hee => Prod.ext ((key e he).1.trans (key e' aux_sym_7719).1.symm) (Fin.ext hee))
    _ = auxDef_3660 n p b := card_range _
lemma aux_eq_zero_lem_218 (p : ℕ) : wt (aux_sym_1127 n p none) = 0 := by
  simp [wt, aux_sym_1127, aux_sym_294]
lemma aux_eq_zero_lem_1365 (b : Bool) : wt (optionDef_84 n (some b)) = 0 := by
  simp [wt, optionDef_84, aux_sym_294]
lemma aux_le_lem_6176 : wt (optionDef_84 n none) ≤ 4 * n := by
  unfold wt
  calc #{e : AuxStruct297 n | optionDef_84 n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, optionDef_84, @aux_sym_9302 Val.aux_sym_209] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma sum_prod_exists_lem {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : sumProdDef_5 (aux_sym_7379 := fun _ => X) aux_sym_389 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (AuxStruct297 n → F) → SignType, ∀ x, (t x : aux_sym_7418) =
      ∑ d : Fin 4 → AuxStruct297 n → F, aux_sym_294 (auxDef_157 (aux_sym_1127 n p) d) * ∏ v, (T v (x v) (d v) : aux_sym_7418) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = auxDef_3660 n p (aux_sym_8370 s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases aux_sym_8370 s <;> simp [auxDef_3660, hp]
  choose enc dec hde h_step_7548 hed using fun s => aux_lem_4669 (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, aux_sym_389 s b = v → auxDef_1111 v (aux_sym_8370 s) = s := by decide
  have aux_sym_4289 : ∀ v b, auxDef_1111 (aux_sym_9299 (auxDef_1111 v b)) b = auxDef_1111 v b := fun v b => by
    have := aux_eq_lem_5281 (auxDef_1111 v b); rwa [aux_eq_lem_16427] at this
  refine ⟨fun v x aux_sym_3308 => if ∀ e : AuxStruct297 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < auxDef_3660 n p b) → aux_sym_3308 e = 0 then
    A v x fun s => dec s fun r => aux_sym_3308 (.inl (aux_sym_8370 s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → AuxStruct297 n → F := fun y v e =>
    Sum.elim (fun b => enc (auxDef_1111 v b) (y (auxDef_1111 v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' h_step_17688; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun h_step_17688 (aux_sym_9299 s)) (.inl (aux_sym_8370 s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [aux_eq_lem_5281] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra aux_sym_8036; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 aux_sym_8036
    have hT : ∀ v, ∀ e : AuxStruct297 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < auxDef_3660 n p b) → d v e = 0 := by
      intro v; by_contra aux_sym_6589; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [aux_sym_6589, ↓reduceIte, SignType.coe_zero]
    have hC' : auxDef_157 (aux_sym_1127 n p) d := AuxNs385.aux_lem_23864 hC
    refine ⟨fun s => dec s fun r => d (aux_sym_9299 s) (.inl (aux_sym_8370 s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [aux_eq_lem_16427]
        by_cases hr : (r : ℕ) < auxDef_3660 n p b
        · exact hC' (some b) (.inl b, r) (by rw [aux_sym_1127, @aux_sym_9302 Val.aux_sym_209]; exact ⟨b, rfl, rfl, hr⟩) _ v (aux_sym_4289 v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', h_step_13460⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' h_step_13460
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have h_step_5525 : auxDef_157 (aux_sym_1127 n p) (φ y) := by
      intro ch e he v v' h_step_51869; rcases ch with _ | b
      · simp [aux_sym_1127, aux_sym_294] at he
      · rw [aux_sym_1127, @aux_sym_9302 Val.aux_sym_209] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show auxDef_1111 v b = auxDef_1111 v' b from h_step_51869]
    have h_step_55447 : ∀ v, ∀ e : AuxStruct297 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < auxDef_3660 n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply h_step_7548; rw [hl, aux_eq_lem_16427]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (aux_sym_294 (auxDef_157 (aux_sym_1127 n p) (φ y)) : aux_sym_7418) = 1 by simp only [aux_sym_294, h_step_5525, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (h_step_55447 v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, aux_sym_8090⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v aux_sym_8090]; exact (hde s (y s)).symm

def aux_sym_1972 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : AuxStruct297 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma sum_prod_eq_lem_13 (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → AuxStruct297 n → F, aux_sym_294 (auxDef_157 (optionDef_84 n) d) * ∏ v, mono i (aux_sym_1972 f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (aux_sym_1972 f v (x v) (fun e : AuxStruct297 n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases aux_sym_6589 : v = 0 <;> simp [aux_sym_1972, aux_sym_6589, aux_eq_lem_3262]
  rw [Finset.sum_eq_single (fun _ (e : AuxStruct297 n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : auxDef_157 (optionDef_84 n) fun _ (e : AuxStruct297 n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, aux_sym_294, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra aux_sym_8036
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 aux_sym_8036
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra aux_sym_6589; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [aux_sym_1972, ite_eq_right_of_eq_false _ _ (eq_false aux_sym_6589), aux_eq_zero_lem_1569]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (AuxNs385.aux_lem_23864 hC none (.inr k, r) (by simp [optionDef_84, aux_sym_294]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def AuxNs5969 (st : AuxStruct50 J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => aux_sym_294 (∃ a, st = .inr (some (c, a)))) fun b => cond b (aux_sym_294 (∃ j, st = .inl j)) (aux_sym_294 (st = .inr none))
def aux_sym_1242 (κ : ℕ) (s : optionDef_97) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma aux_iff_lem_227 {aux_sym_9652 : Type} [Fintype aux_sym_9652] (κ : ℕ) (s : optionDef_97) (st : aux_sym_9652 → AuxStruct50 J z) :
    (∀ k, aux_sym_1242 κ s k (wt fun b => AuxNs5969 (st b) k)) ↔ aux_sym_9047 κ s st := by
  have e1 : ∀ c, wt (fun b => AuxNs5969 (st b) (.inl c)) = aux_sym_115 st c := fun c => by
    unfold wt aux_sym_115; congr 1; ext b; simp [AuxNs5969, @aux_sym_9302 Val.aux_sym_209]
  have e2 : ∀ c, wt (fun b => AuxNs5969 (st b) (.inr c)) = 0 ↔ ∀ b, AuxNs5969 (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [aux_sym_1242, aux_sym_9047, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [AuxNs5969, @aux_sym_9302 Val.aux_sym_209] <;> tauto

lemma aux_le_lem_1856 {aux_sym_9652 : Type} [Fintype aux_sym_9652] {κ : ℕ} {st : aux_sym_9652 → AuxStruct50 J z} (h : aux_sym_9047 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [aux_sym_115, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ aux_sym_115 st 0 + aux_sym_115 st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem aux_lem_6710 {B : aux_sym_788 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, sumProdDef_5 (aux_sym_7379 := fun _ => Fin (2 ^ n)) aux_sym_389 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : aux_sym_10109 (AuxStruct50 J z) (AuxStruct297 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = AuxNs5969 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => aux_sym_1319 n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => sum_prod_exists_lem (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => aux_sym_1319 n (w v) then 1 else 0), 0) fun dg => B.aux_sym_102 lo hi dg.1 dg.2 fun v => aux_sym_1319 n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => aux_sym_1127 n (p j) ch) fun _ => optionDef_84 n ch, AuxNs5969,
    fun v st x d => st.elim (fun j => (T j v (aux_sym_1319 n x) d, if v = 0 then -B.h j else 0)) fun o => aux_sym_1972 (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (aux_sym_1319 n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (aux_sym_1319 n (x v)) d : aux_sym_7418) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact aux_lem_28759 _ _ _
        · rw [aux_eq_lem_3262, mul_one]
      simp only [aux_sym_10109.term, Sum.elim_inl, aux_sym_788.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => aux_sym_1319 n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [aux_sym_10109.term, Sum.elim_inr]; rw [sum_prod_eq_lem_13]
      rcases o with _ | dg
      · simp only [f, Option.elim, aux_sym_788.term, Sum.elim_inr, aux_eq_lem_3262]; split_ifs <;> simp [aux_sym_294, *]
      · rfl
  · rintro (j | o)
    · have h0 := aux_le_lem_4376 (n := n) (p j) false; have h1 := aux_le_lem_4376 (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [auxDef_3660, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [aux_eq_zero_lem_1365]
  · rintro (j | o)
    · simp [aux_eq_zero_lem_218]
    · simpa using aux_le_lem_6176
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, aux_sym_1972]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, aux_sym_788.aux_sym_102] <;> rw [abs_le] <;> constructor <;> omega

end aux_sym_3956
end
end aux_sym_4249.AuxNs385
