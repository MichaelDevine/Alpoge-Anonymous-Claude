module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.ArtinGalois.ArtinGaloisNs1264ArtinGaloisIff
public import Proofs.MatrixLinear.LogCotangentMatrixLinearLePart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs876
open PolynomialRingsNs1216

theorem artin_galois_eq_lem_7064 {S : MatrixLinearNs708} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {W : S.G.CoreArithmeticNs62 L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.ConvexMeasureNs74 y) (hy' : W.ConvexMeasureNs74 y') (hb : S.ω.IsAbelianHeightsEqZeroPred8 b y)
    (hb' : S.ω.IsAbelianHeightsEqZeroPred8 b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.ConvexMeasureNs74 z → W.ConvexMeasureNs74 z' → S.ω.IsAbelianHeightsEqZeroPred8 c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.artin_galois_ne_zero_lem_280 hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem artin_galois_prop_lem_168 {S : MatrixLinearNs708} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.CoreArithmeticNs62 L) {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (h : S.abelianHeightsDef_224 δ = H) :
    MatrixLinearNs18 H := by
  have polynomial_rings_eq_lem_148 : ∀ p : S.G.CoreArithmeticNs62 S.E, S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.abelianHeightsDef_224 δ := (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((ArtinGaloisNs2386.artin_galois_le_lem_2636 S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) δ := by
    rw [← h]
    exact (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S δ δ).2 fun _ _ _ h0 => h0
  refine ArtinGaloisNs1264.artin_galois_prop_lem_512 S H polynomial_rings_eq_lem_148 (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322] at hW
  obtain ⟨c, ξ, x, hξ, hx, h_step_hyp_35494, hxc, hrel⟩ := hW.convex_measure_exists_lem_112 S.homogeneous
  rw [← hd, artin_galois_eq_lem_7064 hy' hx hb' hxc, artin_galois_eq_lem_7064 hy hξ hb h_step_hyp_35494]
  exact MatrixLinearNs1694.matrix_linear_le_of_mvpoly_poly_lem_34 ξ x hrel

end Corollaries.LogCotangent.PolynomialRingsNs876
