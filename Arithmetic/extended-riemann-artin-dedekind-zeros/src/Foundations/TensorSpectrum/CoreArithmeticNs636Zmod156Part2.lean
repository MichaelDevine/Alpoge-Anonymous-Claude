module
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028BitonicCompareSwap
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorSpectrum.CoreArithmeticNs636
open CombinatoricsGraphNs1028
set_option linter.unusedSectionVars false

abbrev zmodDef_156 (u : ℕ) := List (BitHypercube u × Fin u)
def core_arithmetic_le_lem {u} (b : ZMod 2) (p : BitHypercube u) : BitHypercube (u + 1) := Fin.cons b p
def lift {u} (L : zmodDef_156 u) : zmodDef_156 (u + 1) := L.map fun l => (core_arithmetic_le_lem 0 l.1, l.2.succ)
def IsInjProdExistsPred : ∀ u, zmodDef_156 u
  | 0 => []
  | u + 1 => (core_arithmetic_le_lem 1 0, 0) :: lift (IsInjProdExistsPred u)
def combinatorics_graph_le_lem_18 : ∀ u, zmodDef_156 u
  | 0 => []
  | u + 1 => lift (combinatorics_graph_le_lem_18 u) ++ (core_arithmetic_le_lem 1 1, 0) :: lift (IsInjProdExistsPred u)
def absDef_348 : ∀ u, zmodDef_156 u
  | 0 => []
  | u + 1 => (core_arithmetic_le_lem 1 1, 0) :: lift (absDef_348 u)
def val : ∀ {u}, BitHypercube u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma zmod_eq_zero_lem_64 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma core_arithmetic_lt_lem_32 (a b) (p q : BitHypercube u) : core_arithmetic_le_lem a p + core_arithmetic_le_lem b q = core_arithmetic_le_lem (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [core_arithmetic_le_lem]
lemma zmod_eq_zero_lem_70 {P : BitHypercube (u + 1) → Prop} (h0 : ∀ p, P (core_arithmetic_le_lem 0 p)) (h1 : ∀ p, P (core_arithmetic_le_lem 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases zmod_eq_zero_lem_64 (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma mvpoly_poly_iff_lem_60 (p : BitHypercube u) : val (core_arithmetic_le_lem 0 p) = val p := by
  simp [val, core_arithmetic_le_lem]
lemma polynomial_rings_iff_lem_60 (p : BitHypercube u) : val (core_arithmetic_le_lem 1 p) = 2 ^ u + val p := by
  simp [val, core_arithmetic_le_lem, show (1 : ZMod 2).val = 1 from rfl]
lemma zmod_eq_zero_lem_54 : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma tensor_liouville_eq_zero_lem_2 (p : BitHypercube u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : BitHypercube (u + 1)) = core_arithmetic_le_lem 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using zmod_eq_zero_lem_70 with
    | h0 p => rw [core_arithmetic_lt_lem_32, zero_add, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60, pow_succ]; have := ih p; omega
    | h1 p => rw [core_arithmetic_lt_lem_32, zmod_eq_zero_lem_54, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60, pow_succ]; have := ih p; omega
lemma artin_galois_eq_zero_lem_6 : val (0 : BitHypercube u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : BitHypercube (u + 1)) = core_arithmetic_le_lem 0 0 from (Fin.cons_self_tail 0).symm, mvpoly_poly_iff_lem_60, ih]

noncomputable def card_exists_lem_2 : zmodDef_156 u → (BitHypercube u → α) → BitHypercube u → α
  | [], it => it
  | l :: L, it => card_exists_lem_2 L (bitonicCompareSwap l it)
lemma core_arithmetic_lt_lem_784 (L L' : zmodDef_156 u) (it : BitHypercube u → α) : card_exists_lem_2 (L ++ L') it = card_exists_lem_2 L' (card_exists_lem_2 L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma core_arithmetic_prop_lem_1572 (L L' : zmodDef_156 u) (it : BitHypercube u → α) (h : bitonicNetworkValid key (L ++ L') it) :
    bitonicNetworkValid key L' (card_exists_lem_2 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma core_arithmetic_eq_lem_25288 (l : BitHypercube u × Fin u) (it : BitHypercube (u + 1) → α) (b) :
    (fun p => bitonicCompareSwap (core_arithmetic_le_lem 0 l.1, l.2.succ) it (core_arithmetic_le_lem b p)) = bitonicCompareSwap l fun p => it (core_arithmetic_le_lem b p) := by
  funext p
  simp only [bitonicCompareSwap, core_arithmetic_lt_lem_32, add_zero, show core_arithmetic_le_lem b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma core_arithmetic_eq_lem_10874 (L : zmodDef_156 u) (it : BitHypercube (u + 1) → α) (b p) :
    card_exists_lem_2 (lift L) it (core_arithmetic_le_lem b p) = card_exists_lem_2 L (fun p => it (core_arithmetic_le_lem b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, card_exists_lem_2] at ih ⊢
    rw [ih, core_arithmetic_eq_lem_25288]
lemma core_arithmetic_eq_lem_3726 (L : zmodDef_156 u) (it : BitHypercube (u + 1) → α) (b) (h : bitonicNetworkValid key (lift L) it) :
    bitonicNetworkValid key L fun p => it (core_arithmetic_le_lem b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← core_arithmetic_eq_lem_25288]; exact ih _ h.2)
    have := h.1 (core_arithmetic_le_lem b p); simp only [core_arithmetic_lt_lem_32, add_zero] at this; exact this hp
lemma matrix_linear_prop_of_surj_lem_4 (x p : BitHypercube u) (it : BitHypercube (u + 1) → α) :
    bitonicCompareSwap (core_arithmetic_le_lem 1 x, 0) it (core_arithmetic_le_lem 0 p) = min (it (core_arithmetic_le_lem 0 p)) (it (core_arithmetic_le_lem 1 (p + x))) := by
  have h0 : core_arithmetic_le_lem 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [bitonicCompareSwap]; rw [h0, if_pos rfl, core_arithmetic_lt_lem_32, zero_add]
lemma core_arithmetic_prop_lem_2390 (x p : BitHypercube u) (it : BitHypercube (u + 1) → α) :
    bitonicCompareSwap (core_arithmetic_le_lem 1 x, 0) it (core_arithmetic_le_lem 1 p) = max (it (core_arithmetic_le_lem 1 p)) (it (core_arithmetic_le_lem 0 (p + x))) := by
  have h0 : core_arithmetic_le_lem 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [bitonicCompareSwap]; rw [h0, if_neg (by decide), core_arithmetic_lt_lem_32, zmod_eq_zero_lem_54]

lemma artin_galois_exists_lem_226 (l) (it : BitHypercube u → α) (p) : ∃ q, bitonicCompareSwap l it p = it q := by
  unfold bitonicCompareSwap
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma abs_exists_lem_224 (L : zmodDef_156 u) (it : BitHypercube u → α) (p) : ∃ q, card_exists_lem_2 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (bitonicCompareSwap l it)
    obtain ⟨r, hr⟩ := artin_galois_exists_lem_226 l it q
    exact ⟨r, hq.trans hr⟩
lemma core_arithmetic_exists_lem_596 (L : zmodDef_156 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BitHypercube u → α) (p) :
    ∃ q, it p = card_exists_lem_2 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, bitonicCompareSwap l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases zmod_eq_zero_lem_64 (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [bitonicCompareSwap, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (bitonicCompareSwap l it) r
    exact ⟨q, hr.symm.trans hq⟩

def CoreArithmeticNs108 (it : BitHypercube u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def matrixDef_658 (it : BitHypercube u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma core_arithmetic_eq_lem_224 {L : zmodDef_156 u} (ih : ∀ it : BitHypercube u → α, matrixDef_658 it → CoreArithmeticNs108 (card_exists_lem_2 L it)) (it : BitHypercube (u + 1) → α)
    (h0 : matrixDef_658 fun p => it (core_arithmetic_le_lem 0 p)) (h1 : matrixDef_658 fun p => it (core_arithmetic_le_lem 1 p))
    (h : ∀ t p q, t ≤ it (core_arithmetic_le_lem 0 p) → t ≤ it (core_arithmetic_le_lem 1 q)) : CoreArithmeticNs108 (card_exists_lem_2 (lift L) it) := by
  intro P Q hPQ
  induction P using zmod_eq_zero_lem_70 <;> induction Q using zmod_eq_zero_lem_70 <;>
    simp only [core_arithmetic_eq_lem_10874, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := abs_exists_lem_224 L (fun p => it (core_arithmetic_le_lem 0 p)) p
    obtain ⟨q', hq⟩ := abs_exists_lem_224 L (fun p => it (core_arithmetic_le_lem 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := tensor_liouville_eq_zero_lem_2 q; omega
  · exact ih _ h1 p q (by omega)

lemma abs_iff_lem_142 (u) : ∀ it : BitHypercube u → α, matrixDef_658 it → CoreArithmeticNs108 (card_exists_lem_2 (IsInjProdExistsPred u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [IsInjProdExistsPred, card_exists_lem_2]
    refine core_arithmetic_eq_lem_224 ih _ ?_ ?_ ?_ <;> simp only [matrix_linear_prop_of_surj_lem_4, core_arithmetic_prop_lem_2390, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60] at hpq ⊢ <;>
        have := tensor_liouville_eq_zero_lem_2 p <;> have := tensor_liouville_eq_zero_lem_2 q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩

lemma CoreArithmeticNs108.monoAbsDef {it : BitHypercube u → α} (h : CoreArithmeticNs108 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := tensor_liouville_eq_zero_lem_2 p; omega

lemma abs_lt_lem_78 (u) : ∀ it : BitHypercube u → α, CoreArithmeticNs108 (card_exists_lem_2 (combinatorics_graph_le_lem_18 u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [combinatorics_graph_le_lem_18, core_arithmetic_lt_lem_784, card_exists_lem_2]
    refine core_arithmetic_eq_lem_224 (abs_iff_lem_142 u) _ ?_ ?_ ?_ <;> simp only [matrix_linear_prop_of_surj_lem_4, core_arithmetic_prop_lem_2390, core_arithmetic_eq_lem_10874] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (core_arithmetic_le_lem 0 p)).monoAbsDef t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (core_arithmetic_le_lem 1 p)).monoAbsDef t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
    · intro p q hpq
      have := tensor_liouville_eq_zero_lem_2 p; have := tensor_liouville_eq_zero_lem_2 q; omega

lemma core_arithmetic_eq_of_mono_lem_10 (hk : Monotone key) (u) : ∀ it : BitHypercube u → α, CoreArithmeticNs108 it → bitonicNetworkValid key (absDef_348 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [absDef_348, bitonicNetworkValid] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : bitonicCompareSwap (core_arithmetic_le_lem 1 1, 0) it = it := by
      funext P
      induction P using zmod_eq_zero_lem_70 with
      | h0 p =>
        rw [matrix_linear_prop_of_surj_lem_4, min_eq_left (hs _ _ ?_)]; rw [mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60]; have := tensor_liouville_eq_zero_lem_2 p; omega
      | h1 p =>
        rw [core_arithmetic_prop_lem_2390, max_eq_left (hs _ _ ?_)]; rw [mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60]; have := tensor_liouville_eq_zero_lem_2 (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (core_arithmetic_le_lem b p))
      (fun p q h => hs _ _ (by simpa [val, core_arithmetic_le_lem] using h)) (core_arithmetic_eq_lem_3726 _ _ b hp)
    have cross p q (hk' : key (it (core_arithmetic_le_lem 0 p)) = key (it (core_arithmetic_le_lem 1 q))) : it (core_arithmetic_le_lem 0 p) = it (core_arithmetic_le_lem 1 q) := by
      have h0 := tensor_liouville_eq_zero_lem_2 (0 : BitHypercube u); have := tensor_liouville_eq_zero_lem_2 p
      rw [zero_add, artin_galois_eq_zero_lem_6] at h0
      have linear_recurrence_eq_lem_486 := hk (hs (core_arithmetic_le_lem 0 p) (core_arithmetic_le_lem 0 1) (by rw [mvpoly_poly_iff_lem_60, mvpoly_poly_iff_lem_60]; omega))
      have linear_recurrence_eq_lem_500 := hk (hs (core_arithmetic_le_lem 0 1) (core_arithmetic_le_lem 1 0) (by rw [mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60]; omega))
      have linear_recurrence_eq_lem_320 := hk (hs (core_arithmetic_le_lem 1 0) (core_arithmetic_le_lem 1 q) (by rw [polynomial_rings_iff_lem_60, polynomial_rings_iff_lem_60, artin_galois_eq_zero_lem_6]; omega))
      have polynomial_rings_eq_lem_418 := h1 (core_arithmetic_le_lem 0 1)
      rw [core_arithmetic_lt_lem_32, zero_add, show (1 + 1 : BitHypercube u) = 0 from funext fun _ => zmod_eq_zero_lem_54] at polynomial_rings_eq_lem_418
      rw [hh 0 p 1 (by order), polynomial_rings_eq_lem_418 (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using zmod_eq_zero_lem_70 <;> induction Q using zmod_eq_zero_lem_70
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma core_arithmetic_lt_lem_218 (u) : (∀ l ∈ IsInjProdExistsPred u, l.1 l.2 = 1) ∧ ∀ l ∈ combinatorics_graph_le_lem_18 u, l.1 l.2 = 1 := by
  induction u <;> simp only [IsInjProdExistsPred, combinatorics_graph_le_lem_18, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, core_arithmetic_le_lem, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem core_arithmetic_eq_lem_4922 : CombinatoricsGraphNs1028.BitonicSortingUniqueness := by
  have hm : ∀ u, (IsInjProdExistsPred u).length = u ∧ (absDef_348 u).length = u := fun u => by
    induction u <;> simp_all [IsInjProdExistsPred, absDef_348, lift]
  have hs : ∀ u, (combinatorics_graph_le_lem_18 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [combinatorics_graph_le_lem_18, lift]; nlinarith
  intro u
  refine ⟨combinatorics_graph_le_lem_18 u ++ absDef_348 u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := core_arithmetic_eq_of_mono_lem_10 hk u _ (abs_lt_lem_78 u it) (core_arithmetic_prop_lem_1572 _ _ _ hp)
    obtain ⟨p', hp'⟩ := core_arithmetic_exists_lem_596 _ (core_arithmetic_lt_lem_218 u).2 it p
    obtain ⟨q', hq'⟩ := core_arithmetic_exists_lem_596 _ (core_arithmetic_lt_lem_218 u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : zmodDef_156 u) (it : BitHypercube u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        bitonicNetworkValid key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := artin_galois_exists_lem_226 l it p
      obtain ⟨q', hq⟩ := artin_galois_exists_lem_226 l it q
      rw [hp, hq]; exact h _ _

end TensorSpectrum.CoreArithmeticNs636
