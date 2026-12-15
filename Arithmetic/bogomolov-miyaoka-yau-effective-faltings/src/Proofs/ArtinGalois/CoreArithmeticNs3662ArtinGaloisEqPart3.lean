import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace ArtinGaloisNs1630

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem artin_galois_eq_lem_3652 {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem supp_eq_lem_36 (IsConvexMeasureExistsPred82 : AbsStruct76) [MatrixLinearNs232 k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : Place k F => max 0 (-P.nat_deg_exists_lem x)).Finite :=
  (IsConvexMeasureExistsPred82 k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem sum_mem_lem_1738 (IsConvexMeasureExistsPred82 : AbsStruct76) [MatrixLinearNs232 k F] {x : F} (hx : x ≠ 0) :
    (core_arithmetic_eq_lem_300 k x).artinGaloisDef_748 = ∑ P ∈ (IsConvexMeasureExistsPred82 k F x hx).toFinset, max 0 (-P.nat_deg_exists_lem x) := by
  unfold SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset _ (s := (IsConvexMeasureExistsPred82 k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [supp_eq_lem IsConvexMeasureExistsPred82 hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, supp_eq_lem IsConvexMeasureExistsPred82 hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem sum_mem_lem_58 (IsConvexMeasureExistsPred82 : AbsStruct76) [MatrixLinearNs232 k F] {x : F} (hx : x ≠ 0) :
    (matrixLinearDef_1382 k x).deg_ne_lem = ∑ P ∈ (IsConvexMeasureExistsPred82 k F x hx).toFinset, max 0 (-P.nat_deg_exists_lem x) := by
  have hsupp := supp_eq_lem_36 (k := k) IsConvexMeasureExistsPred82 hx
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_of_support_subset _ (s := (IsConvexMeasureExistsPred82 k F x hx).toFinset)]
  · unfold matrixLinearDef_1382
    exact Finset.sum_congr rfl fun P _ => by rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hsupp]
  · intro P hP
    unfold matrixLinearDef_1382 at hP
    rw [Finsupp.mem_support_iff, SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem artin_galois_le_lem_894 (IsConvexMeasureExistsPred82 : AbsStruct76) [MatrixLinearNs232 k F] {x : F} (hx : x ≠ 0) :
    0 ≤ matrixLinearDef_1382 k x := by
  have hsupp := supp_eq_lem_36 (k := k) IsConvexMeasureExistsPred82 hx
  intro P
  unfold matrixLinearDef_1382
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hsupp]
  simp

end ArtinGaloisNs1630

open ArtinGaloisNs1630 in
theorem artin_galois_eq_lem_6020 : IsArtinGaloisEqPred250 := by
  intro hPL h_disjoint_hyp_40 _ h_finrank_le_hyp_28 h_ne_zero_hyp_828 IsConvexMeasureExistsPred82 hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := h_ne_zero_hyp_828 k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (IsConvexMeasureExistsPred82 k F x hx0).toFinset, max 0 (-P.nat_deg_exists_lem x) with hd
  rw [sum_mem_lem_1738 IsConvexMeasureExistsPred82 hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := h_disjoint_hyp_40 k F x⁻¹ (IsConvexMeasureExistsPred82 k F x hx0).toFinset hinv
    rw [artin_galois_eq_lem_3652] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.artin_galois_eq_lem_9850 hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (matrixDef_200 k (0 : SchemesCurvesNs8 k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : SchemesCurvesNs8 k F) ≤ (r : ℤ) • matrixLinearDef_1382 k x :=
        smul_nonneg (by positivity) (artin_galois_le_lem_894 IsConvexMeasureExistsPred82 hx0)
      have h := h_finrank_le_hyp_28 k F 0 _ hle
      rw [sub_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, sum_mem_lem_58 IsConvexMeasureExistsPred82 hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end Arithmetic2.CoreArithmeticNs3662
