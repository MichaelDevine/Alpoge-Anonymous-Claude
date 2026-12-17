module

public import Proofs.Finset.FinsetCardOption77

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J AuxStruct224 T T' : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T] [Fintype T']
  {A : AuxNs4452 x w} (aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w) (aux_sym_4369 : AuxStruct224 ↪ T) (em : aux_sym_7954 x ↪ Fin w)
  (e : (Option (aux_sym_5734 x) ⊕ aux_sym_2821 x) ⊕ T ↪ T')

def auxDef_9659 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ AuxStruct224) → F), aux_sym_1152 (fun j k => c (j, k)) →
  ∀ z y, aux_sym_9593 κ (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * aux_decl_947 y b

lemma aux_le_lem_5642 {c : J → Bool ⊕ AuxStruct224 → F} {π : J → J} (h : AuxNs262 c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {aux_sym_9593} {c : J → Bool ⊕ AuxStruct224 → F} {m : J → aux_sym_7954 x → F} {Y : aux_sym_2821 x → aux_sym_5465 J T x w → F}
  {f₁ f₂ : Bool × aux_sym_6424 J x → F}
lemma aux_sym_4546.card_sum_le_lem_51 (h : aux_sym_4546 aux_sym_9593 c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [sum_eq_lem_896]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, aux_sym_6589, sum_eq_lem_896 (I := J), h.one, aux_eq_lem_7033]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => aux_le_lem_5642 (aux_lem_11034 c h.aux_sym_10892) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma aux_sym_4546.sum_le_lem_272 (h5 : auxDef_9659 aux_sym_9593) (h : aux_sym_4546 aux_sym_9593 c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, sum_eq_lem_672]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (aux_iff_lem_977 (L := Unit) (aux_lem_11034 c h.aux_sym_10892) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [aux_sym_3141]; exact (sum_congr rfl fun j _ => sum_eq_lem_896 _).trans sum_comm

lemma sum_lem_99 (z : aux_sym_1357 J AuxStruct224 T x w → F) : wt (fun j => aux_sym_74 aux_sym_4369 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [aux_lem_13047, aux_sym_3141, aux_sym_3141, Fintype.sum_option]; rfl

lemma card_sum_le_lem_66 (h1 : AuxNs2836 A) (h5 : auxDef_9659 aux_sym_9593) {N : ℕ} (hN : card J ≤ N) {z : aux_sym_1357 J AuxStruct224 T x w → F}
    (h : aux_sym_2217 A aux_sym_9593 z * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, aux_sym_5421 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => aux_sym_74 aux_sym_4369 em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := aux_lem_30546 _ aux_sym_4369 em e h1 h
  have aux_sym_7167 := L.card_sum_le_lem_51
  have aux_sym_4350 := L.sum_le_lem_272 h5
  have ha := aux_sym_6537 fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have aux_sym_6643 : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at aux_sym_7167 aux_sym_4350 ha hN
  rw [sum_lem_99]; push_cast
  simp only [aux_sym_5421, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at aux_sym_7167 aux_sym_4350 p ⊢
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_7167 aux_sym_6643,
    mul_le_mul_of_nonneg_right aux_sym_4350 (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha aux_sym_6643, mul_le_mul_of_nonneg_right hN aux_sym_6643,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) aux_sym_6643,
    mul_nonneg aux_sym_6643 p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) aux_sym_6643) p]
end
end aux_sym_4249.AuxNs385.AuxNs5553
