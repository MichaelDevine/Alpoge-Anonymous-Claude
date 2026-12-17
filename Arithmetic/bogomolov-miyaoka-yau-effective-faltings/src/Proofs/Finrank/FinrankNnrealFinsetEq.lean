import Proofs.Derivation.DerivationAlgHomFinsetEq3

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

theorem aux_eq_lem_8260 (E : AuxNs84 Ω F) (β : S.aux_sym_10325) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine AuxNs84.aux_eq_lem_7444 _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem aux_eq_lem_288 (E E' : AuxNs84 Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, aux_eq_lem_8260 M _ ⟨i, P⟩, aux_eq_lem_8260 M _ ⟨i, P⟩, aux_eq_lem_8260 M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem aux_eq_zero_lem_553 : M.push 0 = 0 := by simpa using aux_eq_lem_288 M 0 0

theorem aux_eq_lem_1627 (γ β : S.aux_sym_10325) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, AuxNs84 L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem finsupp_eq_lem_178 (x : aux_sym_9762 Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [aux_eq_lem_8260 M _ ⟨i, P⟩, aux_eq_lem_1627 _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem sum_eq_lem_108 (E : AuxNs84 Ω F) (i : S.ι) :
    (M.push E i).aux_sym_377 = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [aux_eq_zero_lem_553, AuxNs84.aux_sym_377]
  | add E E' h h' =>
    rw [aux_eq_lem_288, Pi.add_apply, AuxNs84.aux_lem_25787, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [finsupp_eq_lem_178, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [AuxNs84.aux_sym_377]
    · simp [Pi.single_eq_of_ne (Ne.symm h), AuxNs84.aux_sym_377]

theorem sum_eq_lem_840 (E : AuxNs84 Ω F) : ∑ i, (M.push E i).aux_sym_377 = E.aux_sym_377 := by
  simp only [sum_eq_lem_108, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [AuxNs84.aux_sym_377, Finsupp.sum]

theorem aux_eq_zero_lem_697 {E : AuxNs84 Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.aux_decl_114) {β : S.aux_sym_10325} (hβ : β ∈ S.aux_decl_114) :
    M.push E β.1 β.2 = 0 := by
  rw [aux_eq_lem_8260]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem finsupp_sum_eq_of_finset_lem_7 {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [finsupp_sum_eq_of_finset_lem, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [finsupp_sum_eq_of_finset_lem, if_neg h])

theorem finsupp_sum_eq_of_finset_lem_8 {D : Finset (aux_sym_9762 Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.aux_sym_10325) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [aux_eq_lem_8260, finsupp_sum_eq_of_finset_lem_7 D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [AuxNs699 Ω F] {t : Ω} {X : Frame Ω F} {b : aux_sym_3292 L t} {M}

theorem aux_decl_159 (cl : AuxNs2638) (aux_sym_2765 : AuxNs5595) (aux_sym_6762 : AuxNs5246) (rr : finrankSumDef_3) (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F)
    (hM : AuxNs6188 X b.1 M) (n : ℤ) (E : AuxNs84 Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.aux_decl_114)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ aux_sym_2928 L (S.K i) = 0 ∧ 0 ≤ (M.push E i).aux_sym_377)
    (h2 : ∀ β ∈ S.aux_decl_114, β.1 ∈ T → (S.aux_sym_2786 β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).aux_sym_377)
    (h4 : 0 < (n - 1) * (2 * aux_sym_2928 Ω F - 2) + E.aux_sym_377) :
    (finrank L (S.aux_sym_4509 n (M.push E)) : ℤ) = (2 * n - 1) * (aux_sym_2928 Ω F - 1) + E.aux_sym_377 ∧
      ∀ y ∈ S.aux_sym_4509 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.aux_sym_4658 X n i q ≤ 1) ∧ M.aux_sym_8801 X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => aux_eq_zero_lem_697 M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_eq_lem_840,
    aux_sym_2765.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).aux_sym_377 = n * (2 * aux_sym_2928 Ω F - 2) + E.aux_sym_377 := by
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, cl.fld_1093]
  have aux_sym_7858 := cl.fld_1690 Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end aux_sym_5167.AuxNs6291.AuxNs253
