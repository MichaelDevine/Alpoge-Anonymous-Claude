module

public import Proofs.Polynomial.PolyFilterLogNe2
public import Proofs.Topology.EventuallyFilterExpLe4
import Proofs.Finset.LogFinsetCard37
import Proofs.Polynomial.PolyLogFinsetLe5
import Proofs.Polynomial.PolyFilterLog6

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

theorem aux_decl_49 {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (aux_sym_2072 (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (AuxNs423.log_card_le_of_finset_lem_18 F T y hS h).trans (F.mono _ _ y
    (AuxNs451.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [AuxNs423.aux_sym_4809]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [AuxNs423.eq_of_finset_lem_246 hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem le_of_finset_lem_101 (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    AuxNs423.finsetDef_89 F y (insert q A) - AuxNs423.finsetDef_89 F y A ≤
      AuxNs423.finsetDef_89 F y (insert q S) - AuxNs423.finsetDef_89 F y S := by
  have h1 := F.log_finset_le_lem_29 (M := Bool) (finset_aux (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v aux_sym_6589 => by
      unfold finset_aux at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA aux_sym_6589)
      · exact absurd rfl hx) q
  have h2 : F.val (aux_sym_2072 (finset_aux (A := Bool) (insert q A)) y) ≤ F.val (aux_sym_2072 (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then finset_aux (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (AuxNs451.sub' (fun _ b => (b, b)) fun x => ?_) (ne_zero_of_finset_lem_31 _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [finset_aux]
    split_ifs <;> first | rfl | grind
  rw [F.log_card_eq_of_finset_lem_3] at h2
  have h3 := h2.trans h1
  rw [F.log_card_eq_of_finset_lem_3] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold AuxNs423.finsetDef_89
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem finset_le_lem_6 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, AuxNs423.finsetDef_89 F y (B ∪ S) - AuxNs423.finsetDef_89 F y S ≤
      AuxNs423.finsetDef_89 F y (B ∪ (S ∩ T)) - AuxNs423.finsetDef_89 F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.le_of_finset_lem_101 y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold AuxNs423.finsetDef_89 at this
  linarith

theorem aux_le_lem_7394 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine AuxNs2246.aux_le_lem_605 (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := AuxNs423.log_le_lem_405 F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.aux_sym_1976 a b) (F.aux_sym_1976 b c)) (F.aux_sym_1976 c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end AuxStruct18

end aux_sym_4249
