module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs912

def matrixLinearDef_604 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508) (hs : ω.IsMvpolyPolySumExistsPred) (hc : ω.Closed2) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : MatrixLinearNs708 where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem polynomial_rings_prop_of_mvpoly_poly_lem_674 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508) (hs : ω.IsMvpolyPolySumExistsPred) (hc : ω.Closed2) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (matrixLinearDef_604 hρ ω G hs hc E).IsMvpolyPolyPropPred26 (Sum.elim ρ σ) ω.c := by
  let S := matrixLinearDef_604 hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx h_step_hyp_43982 => ?_⟩
  have core_arithmetic_prop_lem_2620 : S.ω.IsAbelianHeightsEqZeroPred8 o x := ⟨ho, hx, fun i => h_step_hyp_43982 (Sum.inl i)⟩
  refine ⟨core_arithmetic_prop_lem_2620, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact PolynomialRingsNs1216.sum_mem_lem_1618 S.homogeneous core_arithmetic_prop_lem_2620 hb i (D.restrictScalars S.k)

end PolynomialRingsNs912

open PolynomialRingsNs912 in
theorem polynomial_rings_eq_lem_2980 : PolynomialRingsNs912 := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω PolynomialRingsNs712 hs hc σ hσ hcard h_step_hyp_29196 h_step_hyp_17474 E _ _ _ z P hP h_step_hyp_23300
  have hσ' : Homogeneous2 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have h_card_le_hyp_198 : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [h_step_hyp_29196 i, h_step_hyp_17474 i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.ArtinGaloisNs2186 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, h_step_hyp_23300 i]
  rcases hG (matrixLinearDef_604 hρ ω PolynomialRingsNs712 hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (polynomial_rings_prop_of_mvpoly_poly_lem_674 hρ ω PolynomialRingsNs712 hs hc E σ) h_card_le_hyp_198
    hd hcd z P hP hon with ⟨H, hH, h_le_hyp_12056⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => h_le_hyp_12056 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, wittSubspaceDef_390, add_assoc]
    rfl

end Corollaries.LogCotangent
