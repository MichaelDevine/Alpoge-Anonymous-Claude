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
lemma core_arithmetic_lt_lem_32 (a b) (p q : BitHypercube u) : core_arithmetic_le_lem a p + core_arithmetic_le_lem b q = core_arithmetic_le_lem (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma zmod_eq_zero_lem_70 {P : BitHypercube (u + 1) → Prop} (h0 : ∀ p, P (core_arithmetic_le_lem 0 p)) (h1 : ∀ p, P (core_arithmetic_le_lem 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma mvpoly_poly_iff_lem_60 (p : BitHypercube u) : val (core_arithmetic_le_lem 0 p) = val p := by simp [val, core_arithmetic_le_lem]
lemma polynomial_rings_iff_lem_60 (p : BitHypercube u) : val (core_arithmetic_le_lem 1 p) = 2 ^ u + val p := by simp [val, core_arithmetic_le_lem, ZMod.val_one]
lemma zmod_eq_zero_lem_54 : (1 + 1 : ZMod 2) = 0 := by decide
lemma tensor_liouville_eq_zero_lem_2 (p : BitHypercube u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : BitHypercube (u + 1)) = core_arithmetic_le_lem 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using zmod_eq_zero_lem_70 <;> simp only [e, core_arithmetic_lt_lem_32, zmod_eq_zero_lem_54, zero_add, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60, pow_succ] <;>
      grind
lemma artin_galois_eq_zero_lem_6 : val (0 : BitHypercube u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def card_exists_lem_2 : zmodDef_156 u → (BitHypercube u → α) → BitHypercube u → α
  | [], it => it
  | l :: L, it => card_exists_lem_2 L (bitonicCompareSwap l it)
lemma core_arithmetic_lt_lem_784 (L L' : zmodDef_156 u) (it : BitHypercube u → α) : card_exists_lem_2 (L ++ L') it = card_exists_lem_2 L' (card_exists_lem_2 L it) := by
  induction L generalizing it <;> simp [card_exists_lem_2, *]
lemma core_arithmetic_prop_lem_1572 (L L' : zmodDef_156 u) (it : BitHypercube u → α) (h : bitonicNetworkValid key (L ++ L') it) :
    bitonicNetworkValid key L' (card_exists_lem_2 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma core_arithmetic_eq_lem_25288 (l : BitHypercube u × Fin u) (it : BitHypercube (u + 1) → α) (b) :
    (fun p => bitonicCompareSwap (core_arithmetic_le_lem 0 l.1, l.2.succ) it (core_arithmetic_le_lem b p)) = bitonicCompareSwap l fun p => it (core_arithmetic_le_lem b p) := by
  ext p; simp only [bitonicCompareSwap, core_arithmetic_lt_lem_32, add_zero]; rfl
lemma core_arithmetic_eq_lem_10874 (L : zmodDef_156 u) (it : BitHypercube (u + 1) → α) (b p) :
    card_exists_lem_2 (lift L) it (core_arithmetic_le_lem b p) = card_exists_lem_2 L (fun p => it (core_arithmetic_le_lem b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [card_exists_lem_2, ← core_arithmetic_eq_lem_25288]; exact ih _
lemma core_arithmetic_eq_lem_3726 (L : zmodDef_156 u) (it : BitHypercube (u + 1) → α) (b) (h : bitonicNetworkValid key (lift L) it) :
    bitonicNetworkValid key L fun p => it (core_arithmetic_le_lem b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [core_arithmetic_lt_lem_32, add_zero] using h.1 (core_arithmetic_le_lem b p), core_arithmetic_eq_lem_25288 l it b ▸ ih _ h.2⟩
lemma matrix_linear_prop_of_surj_lem_4 (x p : BitHypercube u) (it : BitHypercube (u + 1) → α) :
    bitonicCompareSwap (core_arithmetic_le_lem 1 x, 0) it (core_arithmetic_le_lem 0 p) = min (it (core_arithmetic_le_lem 0 p)) (it (core_arithmetic_le_lem 1 (p + x))) := by
  simp only [bitonicCompareSwap, core_arithmetic_lt_lem_32, zero_add]; exact if_pos rfl
lemma core_arithmetic_prop_lem_2390 (x p : BitHypercube u) (it : BitHypercube (u + 1) → α) :
    bitonicCompareSwap (core_arithmetic_le_lem 1 x, 0) it (core_arithmetic_le_lem 1 p) = max (it (core_arithmetic_le_lem 1 p)) (it (core_arithmetic_le_lem 0 (p + x))) := by
  simp only [bitonicCompareSwap, core_arithmetic_lt_lem_32, zmod_eq_zero_lem_54]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma artin_galois_exists_lem_226 (l) (it : BitHypercube u → α) (p) : ∃ q, bitonicCompareSwap l it p = it q := by
  unfold bitonicCompareSwap; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma abs_exists_lem_224 (L : zmodDef_156 u) (it : BitHypercube u → α) (p) : ∃ q, card_exists_lem_2 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (bitonicCompareSwap l it); exact (artin_galois_exists_lem_226 l it q).imp fun _ => e.trans
lemma core_arithmetic_exists_lem_596 (L : zmodDef_156 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BitHypercube u → α) (p) :
    ∃ q, it p = card_exists_lem_2 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = bitonicCompareSwap l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [bitonicCompareSwap, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def CoreArithmeticNs108 (it : BitHypercube u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def matrixDef_658 (it : BitHypercube u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma core_arithmetic_eq_lem_224 {L : zmodDef_156 u} (ih : ∀ it : BitHypercube u → α, matrixDef_658 it → CoreArithmeticNs108 (card_exists_lem_2 L it)) (it : BitHypercube (u + 1) → α)
    (h0 : matrixDef_658 fun p => it (core_arithmetic_le_lem 0 p)) (h1 : matrixDef_658 fun p => it (core_arithmetic_le_lem 1 p))
    (h : ∀ t p q, t ≤ it (core_arithmetic_le_lem 0 p) → t ≤ it (core_arithmetic_le_lem 1 q)) : CoreArithmeticNs108 (card_exists_lem_2 (lift L) it) := by
  intro p q
  induction p using zmod_eq_zero_lem_70 with
  | h0 p =>
    induction q using zmod_eq_zero_lem_70 with
    | h0 q => simpa only [mvpoly_poly_iff_lem_60, core_arithmetic_eq_lem_10874] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := abs_exists_lem_224 L (fun p => it (core_arithmetic_le_lem 0 p)) p
      obtain ⟨_, e'⟩ := abs_exists_lem_224 L (fun p => it (core_arithmetic_le_lem 1 p)) q
      rw [core_arithmetic_eq_lem_10874, core_arithmetic_eq_lem_10874, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using zmod_eq_zero_lem_70 with
    | h0 q => rw [mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60]; have := tensor_liouville_eq_zero_lem_2 q; omega
    | h1 q => simpa only [polynomial_rings_iff_lem_60, core_arithmetic_eq_lem_10874, add_le_add_iff_left] using ih _ h1 p q

lemma abs_iff_lem_142 (u) : ∀ it : BitHypercube u → α, matrixDef_658 it → CoreArithmeticNs108 (card_exists_lem_2 (IsInjProdExistsPred u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : BitHypercube u, val p < 2 ^ u := fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega
    refine core_arithmetic_eq_lem_224 ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [matrix_linear_prop_of_surj_lem_4, core_arithmetic_prop_lem_2390, add_zero, le_min_iff, le_max_iff, H, mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma CoreArithmeticNs108.monoAbsDef {it : BitHypercube u → α} (h : CoreArithmeticNs108 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := tensor_liouville_eq_zero_lem_2 p; omega)⟩

lemma abs_lt_lem_78 (u) : ∀ it : BitHypercube u → α, CoreArithmeticNs108 (card_exists_lem_2 (combinatorics_graph_le_lem_18 u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [combinatorics_graph_le_lem_18, core_arithmetic_lt_lem_784]
    refine core_arithmetic_eq_lem_224 (abs_iff_lem_142 u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (core_arithmetic_le_lem 0 p)).monoAbsDef t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (core_arithmetic_le_lem 1 p)).monoAbsDef t <;>
      simp only [matrix_linear_prop_of_surj_lem_4, core_arithmetic_prop_lem_2390, le_min_iff, le_max_iff, core_arithmetic_eq_lem_10874, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := tensor_liouville_eq_zero_lem_2 p; omega⟩
    · have := tensor_liouville_eq_zero_lem_2 p; have := tensor_liouville_eq_zero_lem_2 q; omega

lemma core_arithmetic_eq_of_mono_lem_10 (hk : Monotone key) (u) : ∀ it : BitHypercube u → α, CoreArithmeticNs108 it → bitonicNetworkValid key (absDef_348 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (core_arithmetic_le_lem 0 p) ≤ it (core_arithmetic_le_lem 1 q) := fun p q => h _ _ (by
      rw [mvpoly_poly_iff_lem_60, polynomial_rings_iff_lem_60]; have := tensor_liouville_eq_zero_lem_2 p; omega)
    rw [show bitonicCompareSwap (core_arithmetic_le_lem 1 1, 0) it = it from funext (zmod_eq_zero_lem_70 (fun p => by rw [matrix_linear_prop_of_surj_lem_4, min_eq_left (le ..)])
      fun p => by rw [core_arithmetic_prop_lem_2390, max_eq_left (le ..)])] at h2
    have matrixLinearDef_936 := ih _ (fun p q e => h _ _ (by rwa [mvpoly_poly_iff_lem_60, mvpoly_poly_iff_lem_60])) (core_arithmetic_eq_lem_3726 _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [polynomial_rings_iff_lem_60, polynomial_rings_iff_lem_60]; omega)) (core_arithmetic_eq_lem_3726 _ _ 1 h2)
    have cr : ∀ p q, key (it (core_arithmetic_le_lem 0 p)) = key (it (core_arithmetic_le_lem 1 q)) → it (core_arithmetic_le_lem 0 p) = it (core_arithmetic_le_lem 1 q) :=
      fun p q e => by
        have a := hk (h (core_arithmetic_le_lem 0 p) (core_arithmetic_le_lem 0 (0 + 1)) (by
          rw [mvpoly_poly_iff_lem_60, mvpoly_poly_iff_lem_60]; have := tensor_liouville_eq_zero_lem_2 p; have := tensor_liouville_eq_zero_lem_2 (0 : BitHypercube u); rw [artin_galois_eq_zero_lem_6] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (core_arithmetic_le_lem 1 0) (core_arithmetic_le_lem 1 q) (by rw [polynomial_rings_iff_lem_60, polynomial_rings_iff_lem_60, artin_galois_eq_zero_lem_6]; omega))
        have d := h1 (core_arithmetic_le_lem 1 0)
        simp only [core_arithmetic_lt_lem_32, zmod_eq_zero_lem_54] at d
        exact (matrixLinearDef_936 _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact zmod_eq_zero_lem_70 (fun p => zmod_eq_zero_lem_70 (matrixLinearDef_936 p) (cr p)) fun p =>
      zmod_eq_zero_lem_70 (fun q e => (cr q p e.symm).symm) (g1 p)

theorem core_arithmetic_eq_lem_4922 : CombinatoricsGraphNs1028.BitonicSortingUniqueness := by
  intro u
  have lm : ∀ u, (IsInjProdExistsPred u).length = u := fun u => by induction u <;> simp [IsInjProdExistsPred, lift, *]
  have mvpoly_poly_le_of_submodule_lem : ∀ u, (absDef_348 u).length = u := fun u => by induction u <;> simp [absDef_348, lift, *]
  have artin_galois_le_lem_820 : ∀ u, (combinatorics_graph_le_lem_18 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [combinatorics_graph_le_lem_18, lift, lm]; nlinarith
  have polynomial_rings_eq_lem_1228 : ∀ {u} {L : zmodDef_156 u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have polynomial_rings_eq_lem_7108 : ∀ u, ∀ l ∈ IsInjProdExistsPred u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [IsInjProdExistsPred]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, polynomial_rings_eq_lem_1228 ih⟩
  have core_arithmetic_eq_lem_9548 : ∀ u, ∀ l ∈ combinatorics_graph_le_lem_18 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [combinatorics_graph_le_lem_18]
    | succ u ih => exact List.forall_mem_append.2 ⟨polynomial_rings_eq_lem_1228 ih, List.forall_mem_cons.2 ⟨rfl, polynomial_rings_eq_lem_1228 (polynomial_rings_eq_lem_7108 u)⟩⟩
  refine ⟨combinatorics_graph_le_lem_18 u ++ absDef_348 u, by rw [List.length_append, mvpoly_poly_le_of_submodule_lem]; nlinarith [artin_galois_le_lem_820 u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := core_arithmetic_exists_lem_596 _ (core_arithmetic_eq_lem_9548 u) it p; obtain ⟨q, e'⟩ := core_arithmetic_exists_lem_596 _ (core_arithmetic_eq_lem_9548 u) it q
    rw [e, e']; exact core_arithmetic_eq_of_mono_lem_10 hk u _ (abs_lt_lem_78 u it) (core_arithmetic_prop_lem_1572 _ _ _ h) p q
  · induction combinatorics_graph_le_lem_18 u ++ absDef_348 u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := artin_galois_exists_lem_226 l it p; obtain ⟨q, e'⟩ := artin_galois_exists_lem_226 l it q
      rw [e, e']; exact h p q

end TensorSpectrum.CoreArithmeticNs636
