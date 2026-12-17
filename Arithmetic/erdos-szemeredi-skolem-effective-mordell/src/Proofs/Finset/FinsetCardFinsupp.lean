module

public import Proofs.Finset.FinsetCardSumLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5826
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def aux_decl_383 (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def AuxNs6111 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  aux_decl_383 vr (fun (_ : G) _ => D) j < H 0 + aux_decl_383 vr n j ∧ H 0 + aux_decl_383 vr n j ≤ H j + aux_decl_383 vr (fun (_ : G) _ => D) j

def aux_sym_257 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if AuxNs6111 H D vr n then 2 ^ (aux_decl_383 vr (fun (_ : G) _ => D) (.last r) - aux_decl_383 vr n (.last r)) else 0

lemma card_le_lem_74 (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    aux_decl_383 vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def aux_sym_10904 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : aux_sym_2678 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_eq_lem_913 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), aux_sym_10904 h D vr n k = h + aux_decl_383 vr n j - aux_decl_383 vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [aux_sym_10904, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [aux_decl_383, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma aux_eq_lem_5944 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    aux_decl_350 (aux_sym_10904 h D vr n) = h + aux_decl_383 vr n (.last r) - aux_decl_383 vr (fun (_ : G) _ => D) (.last r) := by
  rw [← sum_eq_lem_913, aux_decl_350]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have aux_sym_6142 : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le aux_sym_6142).ne
  have h0 : 0 ≠ k := by omega
  simp [aux_sym_10904, this, h0] at hk

lemma aux_iff_lem_1328 (vr : C → Fin r) (n : G → C → ℕ) : auxDef_7234 H r (aux_sym_10904 (H 0) D vr n) ↔ AuxNs6111 H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [sum_eq_lem_913] at this; omega
  · have := h ⟨j, hj⟩
    have e := sum_eq_lem_913 (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma prod_eq_lem {X : Type} (S : Finset X) (e : X → aux_sym_2678) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : aux_sym_7418) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma finsupp_prod_lem (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * aux_sym_4773 H (r + 1) (aux_sym_6377 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * aux_sym_257 H D vr n : ℤ) : ℚ) := by
  simp only [prod_eq_lem, aux_sym_6377, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [aux_sym_4773, aux_eq_lem_6769]
  change _ * (if auxDef_7234 H (r + 1) (aux_sym_10904 (H 0) D vr n) then _ * (2 : ℚ) ^ (-aux_decl_350 (aux_sym_10904 (H 0) D vr n)) else 0) = _
  rw [aux_iff_lem_1328, aux_sym_257, aux_eq_lem_5944]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end aux_sym_4249.AuxNs385.AuxNs5826
