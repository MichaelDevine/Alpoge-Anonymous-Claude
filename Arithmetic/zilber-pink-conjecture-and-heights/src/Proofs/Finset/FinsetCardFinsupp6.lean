module
public import Proofs.ZMod.ZmodFinsetCardLe13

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
    aux_decl_383 vr n j ≤ card G * (card C * m) := by
  unfold aux_decl_383
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def aux_sym_10904 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : aux_sym_2678 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_eq_lem_913 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), aux_sym_10904 h D vr n k = h + aux_decl_383 vr n j - aux_decl_383 vr (fun (_ : G) _ => D) j := by
  simp only [aux_sym_10904, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, aux_decl_383, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma aux_eq_lem_5944 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    aux_decl_350 (aux_sym_10904 h D vr n) = h + aux_decl_383 vr n (.last r) - aux_decl_383 vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (aux_sym_10904 h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [aux_sym_10904, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [aux_decl_350, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using sum_eq_lem_913 (D := D) h vr n (.last r)

lemma aux_iff_lem_1328 (vr : C → Fin r) (n : G → C → ℕ) : auxDef_7234 H r (aux_sym_10904 (H 0) D vr n) ↔ AuxNs6111 H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [sum_eq_lem_913] at this; omega
  · have := hw ⟨j, hj⟩; rw [sum_eq_lem_913 (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma finsupp_prod_lem (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * aux_sym_4773 H (r + 1) (aux_sym_6377 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * aux_sym_257 H D vr n : ℤ) : ℚ) := by
  have aux_sym_8200 : aux_sym_6377 (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (aux_sym_10904 (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, aux_sym_6377, AddMonoidAlgebra.single_mul_single, one_mul, aux_sym_10904]
  rw [aux_sym_8200, aux_sym_4773, aux_eq_lem_6769, aux_eq_lem_5944, aux_sym_257]
  by_cases hw : AuxNs6111 H D vr n
  · have hle : aux_decl_383 vr n (.last r) ≤ aux_decl_383 vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(aux_iff_lem_1328 vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (aux_iff_lem_1328 vr n).1 hw, hw]

end
end aux_sym_4249.AuxNs385.AuxNs5826
