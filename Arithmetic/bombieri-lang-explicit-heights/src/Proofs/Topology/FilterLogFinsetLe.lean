module

public import Proofs.Polynomial.PolyFilterLogNe
public import Proofs.Topology.EventuallyFilterExpLe2
import Proofs.Finset.LogFinsetCardLe7
import Proofs.Polynomial.PolyLogFinsetLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

theorem aux_decl_49 {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (aux_sym_2072 (T m) y)) (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (aux_sym_2072 (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (AuxNs423.log_card_le_of_finset_lem_18 F T y hS h).trans
    (F.aux_sym_81 (AuxNs451.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩

private theorem le_of_finset_lem_101 (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    AuxNs423.finsetDef_89 F y (insert q A) - AuxNs423.finsetDef_89 F y A ≤ AuxNs423.finsetDef_89 F y (insert q S) - AuxNs423.finsetDef_89 F y S := by
  have hc : ∀ z : V → Bool, finset_aux A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v aux_sym_6589 => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA aux_sym_6589)))
  have h1 := F.log_finset_le_lem_29 (finset_aux (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.aux_sym_81 (S := finset_aux (A := Bool) (insert q A)) (AuxNs451.sub' (fun _ a => (a, a)) fun z => by
    simp only [finset_aux, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v aux_sym_6589 => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem aux_sym_6589)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v aux_sym_6589 => (hq u hu).trans (hq v aux_sym_6589).symm) y) h1
  rw [F.log_card_eq_of_finset_lem_3, F.log_card_eq_of_finset_lem_3] at h2
  have aux_sym_5417 : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ aux_sym_5417
  unfold AuxNs423.finsetDef_89
  linarith

theorem finset_le_lem_6 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, AuxNs423.finsetDef_89 F y (B ∪ S) - AuxNs423.finsetDef_89 F y S ≤
      AuxNs423.finsetDef_89 F y (B ∪ S ∩ T) - AuxNs423.finsetDef_89 F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.le_of_finset_lem_101 y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold AuxNs423.finsetDef_89 at hT
  linarith

theorem aux_le_lem_7394 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  have hper : 0 ≤ F.d a b + F.d b c + F.d c a :=
    add_nonneg (add_nonneg (F.aux_sym_1976 ..) (F.aux_sym_1976 ..)) (F.aux_sym_1976 ..)
  refine AuxNs423.aux_le_lem_154 (c := F.d a b + F.d b c + F.d c a) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ (F.d a b + F.d b c + F.d c a) * Real.log (2 * k + 1) :=
    AuxNs423.log_le_lem_405 F ![a, b, c] k
  have aux_sym_5417 : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left aux_sym_5417 hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end AuxStruct18

end aux_sym_4249
