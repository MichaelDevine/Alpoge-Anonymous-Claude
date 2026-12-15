import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.CombinatoricsGraphNs440

theorem card_eq_lem_534 (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = genus δ := by
  rw [Finset.card_sigma, genus]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.CombinatoricsGraphNs440
