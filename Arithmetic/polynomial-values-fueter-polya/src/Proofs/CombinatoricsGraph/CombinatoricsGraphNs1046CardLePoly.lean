module
public import Proofs.PolynomialRings.CombinatoricsGraphNs1046MvpolyPolyCard

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046

namespace CombinatoricsGraphNs456

theorem card_le_of_poly_lem {U : ℕ → ℕ} (hU : IsPolyNcardAbsEqZeroPred U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : Corollaries.Curves.MatrixLinearNs232 ℚ K)
    (hg : 2 ≤ Corollaries.Curves.genus ℚ K) (hM : Corollaries.Curves.IsModel P t y) (hD : Corollaries.Curves.DegreeLe P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (IsConvexMeasureExistsPred82 : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => IsConvexMeasureExistsPred82 p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end CombinatoricsGraphNs456

theorem combinatorics_graph_eq_lem_1596 : CombinatoricsGraphNs456 := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, witt_subspace_eq_zero_lem_174, h_step_hyp_26934⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    CombinatoricsGraphNs456.card_le_of_poly_lem hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact witt_subspace_eq_zero_lem_174 x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => h_step_hyp_26934 w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046
