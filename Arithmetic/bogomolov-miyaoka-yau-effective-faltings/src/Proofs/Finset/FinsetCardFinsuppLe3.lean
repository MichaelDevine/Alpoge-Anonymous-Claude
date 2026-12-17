import Proofs.Derivation.DerivationAlgHomNe2

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs4238
open AuxNs6291 AuxNs3716
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)
include L

theorem sum_le_of_finset_lem_62 (X : Frame k K) (s : Finset (aux_sym_9762 k K)) (hs1 : X.K.support ⊆ s)
    (aux_sym_4074 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (aux_sym_2928 k K : ℤ) - 2 + 2 * aux_sym_7568 k X.x := by
  have aux_sym_8921 : X.K.aux_sym_377 = 2 * (aux_sym_2928 k K : ℤ) - 2 := L.fld_1093 k K X
  rw [aux_lem_15331 X.K s hs1] at aux_sym_8921
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * aux_sym_7568 k X.x := by
    rw [sum_eq_of_finset_lem_92 L (aux_ne_zero_lem_23 X) s aux_sym_4074, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (aux_le_lem_8365 L X P).1
  linarith

theorem aux_ne_zero_lem_616 (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * aux_sym_2928 k K + 4 * aux_sym_7568 k X.x := by
  let s := X.K.support ∪ (AuxNs6291.aux_decl_448 k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have aux_sym_4074 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (aux_lem_449 L (aux_ne_zero_lem_23 X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.aux_sym_61 X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.aux_sym_61 X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (aux_le_lem_8365 L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← sum_eq_of_finset_lem_92 L (aux_ne_zero_lem_23 X) s aux_sym_4074] at hc
  have := sum_le_of_finset_lem_62 L X s hs1 aux_sym_4074
  have hp : (0 : ℤ) ≤ aux_sym_7568 k X.x := by positivity
  zify; linarith

theorem aux_le_lem_10047 (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, aux_sym_7568 k φ ≤ w * (2 * aux_sym_2928 k K + 2 * aux_sym_7568 k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, aux_eq_zero_lem_78]; exact Nat.zero_le _
  have hφ' : φ ∈ aux_sym_2217 k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : aux_sym_9762 k K, P.aux_decl_218 (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.aux_sym_3971 k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (AuxNs6291.aux_decl_448 k X.x).support ∪ (AuxNs6291.aux_decl_448 k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have aux_sym_4074 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (aux_lem_449 L (aux_ne_zero_lem_23 X) h))
  have h_step_49251 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (aux_lem_449 L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := sum_le_of_finset_lem_62 L X s hs1 aux_sym_4074
  zify
  rw [sum_eq_of_finset_lem_92 L h0 s h_step_49251]
  calc ∑ P ∈ s, max 0 (-P.aux_sym_61 φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (aux_sym_2928 k K : ℤ) + 2 * aux_sym_7568 k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem aux_le_lem_1929 (X : Frame k K) (f : K) :
    aux_sym_7568 k (X.D f) ≤ 2 * aux_sym_7568 k f + 2 * aux_sym_2928 k K + 2 * aux_sym_7568 k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, aux_eq_zero_lem_78]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, aux_eq_zero_lem_78]; exact Nat.zero_le _
  let s := X.K.support ∪ (AuxNs6291.aux_decl_448 k X.x).support ∪ (AuxNs6291.aux_decl_448 k f).support ∪
    (AuxNs6291.aux_decl_448 k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have aux_sym_4074 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (aux_lem_449 L (aux_ne_zero_lem_23 X) h)))
  have h_step_49251 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (aux_lem_449 L hf h))
  have h_step_6837 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (aux_lem_449 L hD h)
  zify
  rw [sum_eq_of_finset_lem_92 L hD s h_step_6837]
  have h1 : ∑ P ∈ s, max 0 (-P.aux_sym_61 (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.aux_sym_61 f)) :=
    Finset.sum_le_sum fun P _ => aux_le_lem_6189 L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_eq_of_finset_lem_92 L hf s h_step_49251] at h1
  have := sum_le_of_finset_lem_62 L X s hs1 aux_sym_4074
  linarith

end aux_sym_5167.aux_sym_7037.AuxNs4238
