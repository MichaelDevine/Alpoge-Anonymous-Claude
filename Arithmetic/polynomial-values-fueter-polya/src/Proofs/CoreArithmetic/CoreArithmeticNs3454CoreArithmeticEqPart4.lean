module
public import Proofs.ArtinGalois.CoreArithmeticNs3454PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454

theorem core_arithmetic_eq_lem_13342 : IsArtinGaloisEqPred838 := by
  intro h_step_hyp_59878 h_eq_hyp_3940 F K _ _ _ hK t ht Z
  have h_mem_hyp_2430 : Corollaries.Curves.points_2 F K = IsValAbsExistsPred6 F K := rfl
  rw [h_mem_hyp_2430]
  exact h_eq_hyp_3940 F K (h_step_hyp_59878 F K hK) t _ ht le_rfl Z

end Arithmetic2.CoreArithmeticNs3454
