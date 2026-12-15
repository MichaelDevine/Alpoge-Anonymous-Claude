module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

theorem finrank_exists_of_mono_lem {F : Type} [Field F] [NumberField F]
    (K : ℕ → IntermediateField ℚ F) (hK : Monotone K) (L : ℕ) :
    ∃ j < finrank ℚ F, K (j * L) = K ((j + 1) * L) := by
  by_contra hcon
  push Not at hcon
  have mvpoly_poly_ideal_exists_lem_42 : ∀ n, finrank ℚ (K n) ≤ finrank ℚ F := fun n =>
    Submodule.finrank_le (K n).toSubalgebra.toSubmodule
  have key : ∀ j ≤ finrank ℚ F, j + 1 ≤ finrank ℚ (K (j * L)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K (0 * L))).ne'
    | succ j ih =>
      intro hj
      have h_le_hyp_6356 := ih (by omega)
      have hle : K (j * L) ≤ K ((j + 1) * L) := hK (Nat.mul_le_mul_right L (Nat.le_succ j))
      have hlt : finrank ℚ (K (j * L)) < finrank ℚ (K ((j + 1) * L)) := by
        by_contra IsSumExistsPred28
        exact hcon j (by omega) (IntermediateField.eq_of_le_of_finrank_le hle (not_lt.mp IsSumExistsPred28))
      omega
  have h1 := key _ le_rfl
  have h2 := mvpoly_poly_ideal_exists_lem_42 (finrank ℚ F * L)
  omega

end Corollaries.Integral
