module

public import Proofs.Finset.FinsetCardOption35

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
  refine ⟨fun y => aux_sym_287 n ((aux_sym_1319 l).symm y), fun a => aux_sym_1319 l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [aux_sym_287]
  · by_cases hr : r < l
    · simp [aux_sym_287, hr]
    · simp [aux_sym_287, hr, ha r hr]

def aux_sym_1127 (n p : ℕ) (ch : Option Bool) (e : AuxStruct297 n) : F := aux_sym_294 (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < auxDef_3660 n p b)
def optionDef_84 (n : ℕ) (ch : Option Bool) (e : AuxStruct297 n) : F := aux_sym_294 (ch = none ∧ ∃ k, e.1 = .inr k)

lemma aux_le_lem_4376 (p : ℕ) (b : Bool) : wt (aux_sym_1127 n p (some b)) ≤ auxDef_3660 n p b := by
  refine (card_le_card_of_injOn (t := range (auxDef_3660 n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' aux_sym_7719 k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@aux_sym_9302 Val.aux_sym_209 _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, aux_sym_5336, -⟩ := (@aux_sym_9302 Val.aux_sym_209 _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, aux_sym_5555, -⟩ := (@aux_sym_9302 Val.aux_sym_209 _).1 (mem_filter.1 aux_sym_7719).2
    exact Prod.ext (aux_sym_5336.trans aux_sym_5555.symm) (Fin.ext k)
lemma aux_eq_zero_lem_218 (p : ℕ) : wt (aux_sym_1127 n p none) = 0 := by simp [wt, aux_sym_1127]
lemma aux_eq_zero_lem_1365 (b : Bool) : wt (optionDef_84 n (some b)) = 0 := by simp [wt, optionDef_84]
lemma aux_le_lem_6176 : wt (optionDef_84 n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' aux_sym_7719 k => ?_).trans_eq (by simp)
  obtain ⟨-, a, aux_sym_5336⟩ := (@aux_sym_9302 Val.aux_sym_209 _).1 (mem_filter.1 he).2
  obtain ⟨-, b, aux_sym_5555⟩ := (@aux_sym_9302 Val.aux_sym_209 _).1 (mem_filter.1 aux_sym_7719).2
  simp only [aux_sym_5336, aux_sym_5555, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [aux_sym_5336, aux_sym_5555, k.1]) k.2

lemma sum_prod_exists_lem {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : sumProdDef_5 (aux_sym_7379 := fun _ => X) aux_sym_389 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (AuxStruct297 n → F) → SignType, ∀ x, (t x : aux_sym_7418) =
      ∑ d : Fin 4 → AuxStruct297 n → F, aux_sym_294 (auxDef_157 (aux_sym_1127 n p) d) * ∏ v, (T v (x v) (d v) : aux_sym_7418) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have h_step_42921 : ∀ s, ld s = auxDef_3660 n p (aux_sym_8370 s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 aux_sym_7858 using fun s => aux_lem_4669 (n := n) (l := ld s) (by
    rw [h_step_42921]; cases aux_sym_8370 s <;> simp [auxDef_3660, hp])
  let aux_sym_3195 : AuxStruct297 n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < auxDef_3660 n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, aux_sym_3195 e → d e = 0 then A v x fun s => dec s fun r => d (.inl (aux_sym_8370 s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : aux_sym_7418) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : aux_sym_7418) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (auxDef_1111 v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, aux_eq_lem_5281] using congrFun₂ k (aux_sym_9299 s) (.inl (aux_sym_8370 s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra aux_sym_8036
    have hc := aux_lem_23864 (left_ne_zero_of_mul aux_sym_8036)
    have hz : ∀ v e, aux_sym_3195 e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul aux_sym_8036) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (aux_sym_9299 s) (.inl (aux_sym_8370 s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (aux_sym_9299 s) (.inl (aux_sym_8370 s), r)) s = fun r => d (aux_sym_9299 s) (.inl (aux_sym_8370 s), r) :=
      fun s => aux_sym_7858 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← h_step_42921])
    simp only [Sum.elim_inl, k, aux_eq_lem_16427]
    by_cases hr : r < auxDef_3660 n p b
    · refine hc (some b) _ (aux_eq_lem_2840 ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := aux_eq_lem_5281 (auxDef_1111 v b)
      rwa [aux_eq_lem_16427] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [aux_eq_lem_2840, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (auxDef_1111 v (aux_sym_8370 s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, aux_sym_389 s b = v) → auxDef_1111 v (aux_sym_8370 s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [h_step_42921, aux_eq_lem_16427]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@aux_sym_9302 Val.aux_sym_209 _).1 hm
      exact congrArg (H y · r) hl

def aux_sym_1972 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : AuxStruct297 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma sum_prod_eq_lem_13 (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → AuxStruct297 n → F, aux_sym_294 (auxDef_157 (optionDef_84 n) d) * ∏ v, mono i (aux_sym_1972 f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [aux_eq_lem_2840, one_mul]
    · simp [aux_sym_1972, Fin.prod_univ_four, aux_eq_lem_3262]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra aux_sym_8036
    have hc := aux_lem_23864 (left_ne_zero_of_mul aux_sym_8036)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul aux_sym_8036) v (mem_univ _)
    simp only [aux_sym_1972, aux_eq_lem_9469] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (aux_lem_23864 (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (aux_eq_lem_2840 ⟨rfl, k, rfl⟩) v k trivial).trans ((aux_lem_23864 (left_ne_zero_of_mul (hz k))).2 r)

def AuxNs5969 (st : AuxStruct50 J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => aux_sym_294 (∃ a, st = .inr (some (c, a)))) fun b => cond b (aux_sym_294 (∃ j, st = .inl j)) (aux_sym_294 (st = .inr none))
def aux_sym_1242 (κ : ℕ) (s : optionDef_97) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma aux_iff_lem_227 {aux_sym_9652 : Type} [Fintype aux_sym_9652] (κ : ℕ) (s : optionDef_97) (st : aux_sym_9652 → AuxStruct50 J z) :
    (∀ k, aux_sym_1242 κ s k (wt fun b => AuxNs5969 (st b) k)) ↔ aux_sym_9047 κ s st := by
  have h1 : ∀ c, (wt fun b => AuxNs5969 (st b) (.inl c)) = aux_sym_115 st c := fun c => by
    simp only [wt, aux_sym_115, AuxNs5969, Sum.elim_inl, @aux_sym_9302 Val.aux_sym_209]
  have h2 : (wt fun b => AuxNs5969 (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, AuxNs5969, @aux_sym_9302 Val.aux_sym_209]
  have h3 : (wt fun b => AuxNs5969 (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, AuxNs5969, @aux_sym_9302 Val.aux_sym_209]
  rcases s with _ | _ | _ <;>
    simp only [aux_sym_1242, aux_sym_9047, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma aux_le_lem_1856 {aux_sym_9652 : Type} [Fintype aux_sym_9652] {κ : ℕ} {st : aux_sym_9652 → AuxStruct50 J z} (h : aux_sym_9047 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold aux_sym_115 at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have aux_sym_10106 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e aux_sym_10106
  · fin_cases c <;> simp_all

theorem aux_lem_6710 {B : aux_sym_788 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, sumProdDef_5 (aux_sym_7379 := fun _ => Fin (2 ^ n)) aux_sym_389 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : aux_sym_10109 (AuxStruct50 J z) (AuxStruct297 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = AuxNs5969 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => aux_sym_1319 n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => sum_prod_exists_lem (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => aux_sym_1319 n (x v) then (1, 0) else (0, 0)) fun d => B.aux_sym_102 lo hi d.1 d.2 fun v => aux_sym_1319 n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, aux_sym_788.aux_sym_102, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => aux_sym_1127 n (p j)) fun _ => optionDef_84 n, AuxNs5969, fun v => Sum.elim
    (fun j x d => (T j v (aux_sym_1319 n x) d, if v = 0 then -B.h j else 0)) fun o => aux_sym_1972 (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [aux_sym_10109.term, aux_sym_788.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [aux_lem_28759 i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, aux_eq_lem_3262]
    · refine (sum_prod_eq_lem_13 i (f o) x).trans ?_
      rcases o with _ | d
      · exact (aux_eq_lem_9469 ..).trans (by rw [aux_eq_lem_3262]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (aux_le_lem_4376 _ false) (aux_le_lem_4376 _ true)).trans (by simp only [auxDef_3660, cond]; omega)
    · simp [aux_eq_zero_lem_1365]
  · rintro (j | o)
    · exact (aux_eq_zero_lem_218 _).le
    · exact aux_le_lem_6176
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, aux_sym_1972]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end aux_sym_3956
end
end aux_sym_4249.AuxNs385
