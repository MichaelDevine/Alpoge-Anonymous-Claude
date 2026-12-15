import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586

theorem core_arithmetic_eq_zero_lem_1062 : IsWittPrimeEqZeroPred := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : MatrixLinearStruct30 fun (m : ℕ) (w : ConvexMeasureNs106 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (abs_sum_le_lem_210 D β.1.2), hw.2⟩) (F.sum_prod_mem_of_witt_lem hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := witt_poly_coeff_eq_lem_2 hc.zero (β.1.2 + 1) (-wittWittDef_2 p i ξ) (n β i)
  rw [hg]
  refine artin_galois_mem_of_mvpoly_poly_lem_90 (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.witt_subspace_mem_of_witt_lem β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
