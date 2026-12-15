import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart8

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

theorem sum_mem_lem_1014 (E : SchemesCurvesNs8 Ω F) (β : S.CoreArithmeticNs3758) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => Place L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem core_arithmetic_lt_lem_8 (E E' : SchemesCurvesNs8 Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, sum_mem_lem_1014 M _ ⟨i, P⟩, sum_mem_lem_1014 M _ ⟨i, P⟩, sum_mem_lem_1014 M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem core_arithmetic_eq_zero_lem_270 : M.push 0 = 0 := by simpa using core_arithmetic_lt_lem_8 M 0 0

theorem core_arithmetic_eq_lem_2342 (γ β : S.CoreArithmeticNs3758) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, SchemesCurvesNs8 L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem core_arithmetic_eq_lem_24638 (x : Place Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [sum_mem_lem_1014 M _ ⟨i, P⟩, core_arithmetic_eq_lem_2342 _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem core_arithmetic_eq_lem_3516 (E : SchemesCurvesNs8 Ω F) (i : S.ι) :
    (M.push E i).deg_ne_lem = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [core_arithmetic_eq_zero_lem_270, SchemesCurvesNs8.deg_ne_lem]
  | add E E' h h' =>
    rw [core_arithmetic_lt_lem_8, Pi.add_apply, SchemesCurvesNs8.witt_subspace_le_lem_1044, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [core_arithmetic_eq_lem_24638, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [SchemesCurvesNs8.deg_ne_lem]
    · simp [Pi.single_eq_of_ne (Ne.symm h), SchemesCurvesNs8.deg_ne_lem]

theorem sum_ne_zero_lem_88 (E : SchemesCurvesNs8 Ω F) : ∑ i, (M.push E i).deg_ne_lem = E.deg_ne_lem := by
  simp only [core_arithmetic_eq_lem_3516, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum]

theorem core_arithmetic_eq_zero_lem_360 {E : SchemesCurvesNs8 Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14) {β : S.CoreArithmeticNs3758} (hβ : β ∈ S.convexMeasureDef_14) :
    M.push E β.1 β.2 = 0 := by
  rw [sum_mem_lem_1014]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem sum_mem_lem_1368 {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [sum_mem_lem_34, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [sum_mem_lem_34, if_neg h])

theorem sum_mem_lem_1508 {D : Finset (Place Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.CoreArithmeticNs3758) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [sum_mem_lem_1014, sum_mem_lem_1368 D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [MatrixLinearNs232 Ω F] {t : Ω} {X : Frame Ω F} {b : ArtinGaloisDefsNs6 L t} {M}

theorem matrix_linear_eq_lem_78 (cl : LinearRecurrenceNs64) (artin_galois_le_lem_818 : CoreArithmeticNs3288) (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (rr : FinrankSumStruct12) (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F)
    (hM : IsModel X b.1 M) (n : ℤ) (E : SchemesCurvesNs8 Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ genus L (S.K i) = 0 ∧ 0 ≤ (M.push E i).deg_ne_lem)
    (h2 : ∀ β ∈ S.convexMeasureDef_14, β.1 ∈ T → (S.matrix_linear_eq_lem_3368 β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).deg_ne_lem)
    (h4 : 0 < (n - 1) * (2 * genus Ω F - 2) + E.deg_ne_lem) :
    (finrank L (S.CoreArithmeticStepNs2 n (M.push E)) : ℤ) = (2 * n - 1) * (genus Ω F - 1) + E.deg_ne_lem ∧
      ∀ y ∈ S.CoreArithmeticStepNs2 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.val_le_lem_110 X n i q ≤ 1) ∧ M.norm_le_lem_972 X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => core_arithmetic_eq_zero_lem_360 M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_ne_zero_lem_88,
    artin_galois_le_lem_818.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).deg_ne_lem = n * (2 * genus Ω F - 2) + E.deg_ne_lem := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, cl.val_fld_2456]
  have matrix_linear_eq_lem_9940 := cl.val_fld_3828 Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
