import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank22

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3716
open AuxNs6291
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_sym_210 (P : aux_sym_9762 k K) : P.aux_sym_61 (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold aux_sym_9762.aux_sym_61 aux_sym_9762.localRingDef_6
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem aux_eq_zero_lem_593 : AuxNs6291.aux_decl_448 k (0 : K) = 0 := by
  have h : (Function.support fun P : aux_sym_9762 k K => P.aux_sym_61 (0 : K)) = ∅ := by
    ext P; simp [aux_sym_210]
  unfold AuxNs6291.aux_decl_448 AuxNs84.auxDef_165
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [aux_sym_210]

theorem aux_eq_lem_16440 (D : AuxNs84 k K) (s : Finset (aux_sym_9762 k K)) (hs : D.support ⊆ s) :
    D.aux_sym_5160 = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem aux_lem_15331 (D : AuxNs84 k K) (s : Finset (aux_sym_9762 k K)) (hs : D.support ⊆ s) :
    D.aux_sym_377 = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem aux_le_lem_8523 (D : AuxNs84 k K) : 0 ≤ D.aux_sym_5160 := by
  rw [aux_eq_lem_16440 D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem aux_eq_lem_5003 (f : K) : (aux_sym_7568 k f : ℤ) = (AuxNs6291.aux_decl_448 k f).aux_sym_5160 :=
  Int.toNat_of_nonneg (aux_le_lem_8523 _)

theorem aux_eq_zero_lem_78 : aux_sym_7568 k (0 : K) = 0 := by
  unfold aux_sym_7568
  rw [aux_eq_zero_lem_593]
  simp [AuxNs84.aux_sym_5160]

variable [AuxNs699 k K] (L : AuxNs2638)
include L

theorem aux_sym_171 {f : K} (hf : f ≠ 0) (P : aux_sym_9762 k K) : AuxNs6291.aux_decl_448 k f P = P.aux_sym_61 f := by
  have h : (Function.support fun P : aux_sym_9762 k K => P.aux_sym_61 f).Finite := L.fld_2726 k K f hf
  unfold AuxNs6291.aux_decl_448 AuxNs84.auxDef_165
  rw [dif_pos h]
  rfl

theorem aux_lem_449 {f : K} (hf : f ≠ 0) {P : aux_sym_9762 k K} (h : P.aux_sym_61 f ≠ 0) :
    P ∈ (AuxNs6291.aux_decl_448 k f).support := by
  rw [Finsupp.mem_support_iff, aux_sym_171 L hf]; exact h

theorem sum_eq_of_finset_lem_92 {f : K} (hf : f ≠ 0) (s : Finset (aux_sym_9762 k K))
    (hs : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s) :
    (aux_sym_7568 k f : ℤ) = ∑ P ∈ s, max 0 (-P.aux_sym_61 f) := by
  rw [aux_eq_lem_5003, aux_eq_lem_16440 _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [aux_sym_171 L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, aux_sym_171 L hf] at hP
    exact hs P hP

theorem sum_eq_of_finset_lem_85 {f : K} (hf : f ≠ 0) (s : Finset (aux_sym_9762 k K))
    (hs : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.aux_sym_61 f) = ∑ P ∈ s, max 0 (-P.aux_sym_61 f) := by
  have h0 : (AuxNs6291.aux_decl_448 k f).aux_sym_377 = 0 := L.fld_2902 k K f hf
  rw [aux_lem_15331 _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, aux_sym_171 L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, AuxNs6291.aux_decl_448 k f P = ∑ P ∈ s, (max 0 (P.aux_sym_61 f) - max 0 (-P.aux_sym_61 f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [aux_sym_171 L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem aux_eq_lem_15486 {f : K} (hf : f ≠ 0) (P : aux_sym_9762 k K) : P.aux_sym_61 f⁻¹ = -P.aux_sym_61 f := by
  have h := L.aux_sym_7194 k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.aux_sym_61 (1 : K) = 0 := by
    have := L.fld_124 k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end aux_sym_5167.aux_sym_7037.AuxNs3716
