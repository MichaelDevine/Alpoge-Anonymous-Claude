module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs1390

theorem card_ncard_abs_le_lem (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ IsAbsLePred136 m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem ncard_abs_sum_le_lem_14 (hB : IsCoreArithmeticLePred406) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ IsAbsLePred136 m ≤ G, (IsAbsLePred136 m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ IsAbsLePred136 m ≤ G)
  have hmaps : ∀ m ∈ s, IsAbsLePred136 m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, prop_fld_212⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ IsAbsLePred136 m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, prop_fld_212⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h_le_hyp_13138 : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, card_ncard_abs_le_lem]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ h_le_hyp_13138⟩, h4⟩

end CoreArithmeticNs1390

open CoreArithmeticNs1390 in
theorem core_arithmetic_le_lem_2630 : CoreArithmeticNs1390 := by
  intro h_zmod_eq_hyp_14 hB A G N
  rw [h_zmod_eq_hyp_14, ← ncard_abs_sum_le_lem_14 hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => IsAbsLePred136 m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
