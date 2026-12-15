import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs1176MatrixLinearNs380
set_option autoImplicit false

namespace ProjectiveVarieties.E
open MvPolynomial

theorem abelian_heights_eq_lem_2854 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsLogHeightIdealFinrankIffPred := by
  classical
  intro _ e N d K _ _ B WittSubspaceNs1172
  obtain ⟨T, t1, t2⟩ := e.val_fld_420 K B WittSubspaceNs1172
  obtain ⟨S, s1, s2⟩ := MatrixLinearNs1176.count_2 N d T (t2 0 (Height.logHeight₁_zero.le.trans (zero_le_one.trans WittSubspaceNs1172)))
  refine ⟨(S.image IsAbsExistsPred10).filter fun J => ∃ G : Set (CombinatoricsGraphNs8 N K), (∀ f, f ∈ J ↔ IsSaturated (Ideal.span G) f) ∧
    ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B, ?_, fun J => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨G, g1, g2⟩ =>
      Finset.mem_image.2 ⟨_, s2 G fun f m => ⟨(g2 f m).1, fun α => t2 _ ((g2 f m).2 α)⟩, Ideal.ext fun f => (g1 f).symm⟩)⟩
  refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans s1))).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end ProjectiveVarieties.E
