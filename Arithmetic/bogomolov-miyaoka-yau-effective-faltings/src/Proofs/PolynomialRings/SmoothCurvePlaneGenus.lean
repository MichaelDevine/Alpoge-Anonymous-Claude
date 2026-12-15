import Proofs.ArtinGalois.SmoothCurveSmallModel
import Proofs.PolynomialRings.PlaneModelAlgebraicNumbers

namespace Arithmetic2.SmoothCurve
open MilnorWood PlaneModel MvPolynomial IntermediateField

def PlaneGenus : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, HasLargeHeight G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

theorem lin_indep_submodule_eq_lem_4 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (g : ℕ) : PlaneModel.Genus Ω g ↔ ArtinGaloisNs1868.V.Genus AlgebraicNumbers Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span AlgebraicNumbers {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)} = ArtinGaloisNs1868.V.matrixDef_200 (k := AlgebraicNumbers) D from
      (ArtinGaloisNs1868.V.matrixDef_200 (k := AlgebraicNumbers) D).span_eq]
    rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_94 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] {G : MvPolynomial (Fin 2) AlgebraicNumbers} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental AlgebraicNumbers x) (top : AlgebraicNumbers⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : IsArtinGaloisExistsPred16 AlgebraicNumbers Ω := by
  have alg : IsAlgebraic AlgebraicNumbers⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent AlgebraicNumbers ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin AlgebraicNumbers (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent AlgebraicNumbers ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : AlgebraicNumbers⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective AlgebraicNumbers (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem polynomial_rings_eq_lem_1876 (T : CoreArithmeticNs3310) : PlaneGenus := fun G => and_congr_right fun complex_analytic_eq_zero_of_mvpoly_poly_lem_12 => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : IsFunctionField AlgebraicNumbers Ω := ⟨polynomial_rings_prop_of_mvpoly_poly_lem_94 complex_analytic_eq_zero_of_mvpoly_poly_lem_12.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one AlgebraicNumbers a
        (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.matrix_linear_eq_lem_1638 AlgebraicNumbers Ω fn
    have h := (T.transport AlgebraicNumbers _ _ e.symm _).1 (T.IsCombinatoricsGraphIffPred16 AlgebraicNumbers C).2.2.1
    have := artin_galois_eq_lem_1406 h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[AlgebraicNumbers] Ω)), ?_, e.injective ?_,
      two.trans (((lin_indep_submodule_eq_lem_4 g).1 gen).eq.trans (artin_galois_eq_lem_10456 T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[AlgebraicNumbers] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[AlgebraicNumbers] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.IsCombinatoricsGraphIffPred16 AlgebraicNumbers C).2.2.1
    have := artin_galois_eq_lem_1406 h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (lin_indep_submodule_eq_lem_4 _).2 (artin_galois_eq_lem_10456 T.standard h ▸ ArtinGaloisNs1868.V.matrix_linear_eq_lem_5728)⟩

end Arithmetic2.SmoothCurve
