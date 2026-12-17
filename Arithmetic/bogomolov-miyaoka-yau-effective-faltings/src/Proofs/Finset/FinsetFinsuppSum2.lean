import Proofs.Derivation.DerivationMatrixDet30

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

namespace FinsetFinsuppNs3

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B)

theorem aux_lem_12449 {β : B} {i i' : ℤ} {f : A} (h : Y.G β i f) (hi : i' ≤ i) : Y.G β i' f :=
  fun l hl => h l (lt_of_lt_of_le hl hi)

theorem aux_lem_32478 {β : B} {i : ℤ} {f g : A} (hf : Y.G β i f) (hg : Y.G β i g) : Y.G β i (f - g) :=
  fun l hl => by simp [hf l hl, hg l hl]

theorem aux_eq_lem_2877 {i j : ℕ} (h : aux_sym_6568 i = aux_sym_6568 j) : i = j := by
  unfold aux_sym_6568 at h; omega

theorem aux_exists_lem_330 (β : B) (f : A) : ∃ i, Y.G β i f := by
  let S := (Y.fin f).toFinset
  let M := S.sup (fun x => x.2)
  refine ⟨-(M : ℤ) - 1, fun l hl => ?_⟩
  by_contra aux_sym_8036
  have hmem : (β, (-l - 1).toNat) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    simp only [Function.mem_support]
    have : aux_sym_6568 (-l - 1).toNat = l := by unfold aux_sym_6568; omega
    rw [this]; exact aux_sym_8036
  have := Finset.le_sup (f := fun x : B × ℕ => x.2) hmem
  simp only at this
  omega

theorem aux_decl_412 {β : B} {lo hi : ℤ} {f : A} (h : Y.G β lo f) :
    Y.G β hi (f - ∑ l ∈ Finset.Ico lo hi, Y.c β l f • Y.t β l) := by
  intro l' hl'
  simp only [map_sub, map_sum, map_smul, Y.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hm : l' ∈ Finset.Ico lo hi
  · simp [hm]
  · have : l' < lo := by
      by_contra h2; exact hm (Finset.mem_Ico.2 ⟨by omega, hl'⟩)
    simp [hm, h l' this]

theorem sum_eq_lem_810 (β : B) (f : A) :
    Y.G β 0 (f - ∑ x ∈ (Y.aux_sym_5331 f).support.filter (fun x => x.1 = β), Y.aux_sym_5331 f x • Y.t x.1 (aux_sym_6568 x.2)) := by
  intro l hl
  have hl' : aux_sym_6568 (-l - 1).toNat = l := by unfold aux_sym_6568; omega
  rw [← hl']
  set j := (-l - 1).toNat
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (β, j)]
  · simp [Y.dual, aux_sym_10109.aux_eq_lem_10422]
  · intro x hx aux_sym_8036
    have h1 : x.1 = β := (Finset.mem_filter.1 hx).2
    have h2 : x.2 ≠ j := fun h => aux_sym_8036 (Prod.ext h1 h)
    have : Y.c β (aux_sym_6568 j) (Y.t x.1 (aux_sym_6568 x.2)) = 0 := by
      rw [h1, Y.dual]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun h => h2 (aux_eq_lem_2877 h).symm
    rw [this, mul_zero]
  · intro hn
    have : Y.aux_sym_5331 f (β, j) = 0 := by
      by_contra h0
      exact hn (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, rfl⟩)
    rw [this, zero_mul]

end FinsetFinsuppNs3

open FinsetFinsuppNs3 in
theorem aux_lem_32895 : auxDef_1978 := by
  intro k A B _ _ _ Y
  refine ⟨aux_exists_lem_330 Y, ?_, ?_⟩
  · intro T T'
    apply Finsupp.lhom_ext
    intro x a
    simp [aux_sym_10109.aux_sym_7739, Finsupp.filter_add]
  intro T D N b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D' N' hD hN
    refine ⟨fun β i f hf => aux_lem_12449 Y (b.1 β i f hf) (by omega), fun β hβ f hf => b.2 β ?_ f hf⟩
    exact fun h => hβ (hD h)
  · intro T' b'
    refine ⟨fun β i f hf => ?_, fun β hβ f hf => ?_⟩
    · have h1 := b.1 β _ _ (b'.1 β i f hf)
      have h2 := b'.1 β _ _ (b.1 β i f hf)
      have := aux_lem_32478 Y h1 h2
      refine aux_lem_12449 Y this (le_of_eq (by push_cast; ring))
    · exact aux_lem_32478 Y (b.2 β hβ _ (b'.2 β hβ f hf)) (b'.2 β hβ _ (b.2 β hβ f hf))
  · intro β j lo hi f hf hj
    have hg := b.1 β hi _ (aux_decl_412 Y (hi := hi) hf)
    have h0 := hg j (by omega)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, aux_sym_10109.m, mul_comm]
  · intro f β i hi
    have h0 := hi _ (sum_eq_lem_810 Y β f)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [aux_sym_10109.aux_eq_lem_10422]
    simp only
    rw [h0, map_sum, map_sum, aux_sym_10109.aux_sym_7739, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_smul, smul_eq_mul, Finsupp.smul_apply, Finsupp.filter_apply, aux_sym_10109.aux_eq_lem_10422]
    by_cases hx : x.1 = β
    · subst hx; simp
    · simp [hx, Ne.symm hx]

end aux_sym_5167.AuxNs6291.AuxNs253
