import Proofs.NumberField.NumberFieldDerivationKaehler

namespace aux_sym_5167.AuxNs5459

open aux_sym_5167.V.aux_sym_956 MvPolynomial

theorem aux_lem_30170 : auxDef_7471 := by
  intro k _ V
  classical
  obtain ⟨b, hb⟩ := V.relevant
  have aux_sym_8036 : V.aux_sym_271 b ≠ 0 := by
    intro h
    exact hb (Ideal.Quotient.eq_zero_iff_mem.1 ((FaithfulSMul.algebraMap_eq_zero_iff _ _).1 h))
  let y : Fin (V.M + 1) → V.auxDef_212 := fun i =>
    ⟨V.aux_sym_271 i / V.aux_sym_271 b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  let x : Fin (V.M + 1 + 1) → V.auxDef_212 := Fin.cons 1 fun i => if y i = 0 then 1 else y i
  have hy : ∀ i, y i ∈ IntermediateField.adjoin k (Set.range x) := by
    intro i
    by_cases h : y i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  refine ⟨⟨V.M + 1, x, rfl, ?_, ?_⟩⟩
  · intro i
    refine Fin.cases (by simp [x]) (fun i => ?_) i
    by_cases h : y i = 0 <;> simp [x, h]
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, j, _, rfl⟩ := hz
      have h := div_mem (hy i) (hy j)
      convert h using 1
      apply Subtype.ext
      simp only [y, IntermediateField.coe_div]
      rw [div_div_div_cancel_right₀ aux_sym_8036]
    | algebraMap a => exact IntermediateField.algebraMap_mem _ a
    | add a c _ _ ha hc => exact add_mem ha hc
    | inv a _ ha => exact inv_mem ha
    | mul a c _ _ ha hc => exact mul_mem ha hc

end aux_sym_5167.AuxNs5459
