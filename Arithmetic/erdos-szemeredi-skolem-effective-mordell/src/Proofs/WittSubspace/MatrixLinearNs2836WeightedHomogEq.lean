module
public import Proofs.WittSubspace.PolynomialRingsNs1512MvpolyPolyPrime
public import Proofs.SchemesCurves.PolynomialRingsNs1512SchemesCurvesEq
public import Proofs.PolynomialRings.PolynomialRingsNs1512PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1512PolynomialRingsEq
public import Proofs.PolynomialRings.PolynomialRingsNs1512MvpolyPolyMvpoly
public import Proofs.WittSubspace.PolynomialRingsNs1512WittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
namespace PolynomialRingsNs1512
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem weighted_homog_eq_of_mvpoly_poly_lem_12 {ι k : Type} [Field k] (c : MvPolynomial ι k) :
    (rename (some : ι → Option ι) c).IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using isWeightedHomogeneous_C (fun o : Option ι => o.elim 1 fun _ => 0) a
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf =>
    simpa using hf.mul (isWeightedHomogeneous_X k (fun o : Option ι => o.elim 1 fun _ => 0) (some i))

theorem schemes_curves_mem_lem_314 (hA : PolynomialRingsNs2034) (matrix_eq_zero_lem_168 : IsMvpolyPolyPrimeExistsPred46) (hR : MvpolyPolyPrimeStruct22)
    (hB : IsMvpolyPolyPrimeLtPred8) (hH : IsMvpolyPolyWeightedHomogExistsPred8) : PolynomialRingsNs1512 := by
  intro hIJ h_step_hyp_10226 ι α β γ K _ _ _ _ s s' ρ b n w θ u v π ha hS p _ hp d m z i hz
  obtain ⟨c, hc0, hc⟩ := hS p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) d z hz
  refine ⟨c, hc0, fun j a => ?_⟩
  set G : MvPolynomial (Option ι) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) :=
    (rename some c * (X (some (v j)) * X (some (θ a))) ^ p * X (some (u i)) ^ b * X none ^ (p + b)) ^ m with hG
  have h_eq_hyp_838 : G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) ((p + b) * m) := by
    have hX : ∀ l : ι, (X (some l) : MvPolynomial (Option ι) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 0 := fun l => by
      simpa using isWeightedHomogeneous_X (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun o : Option ι => o.elim 1 fun _ => 0) (some l)
    have hT : (X none : MvPolynomial (Option ι) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 1 := by
      simpa using isWeightedHomogeneous_X (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun o : Option ι => o.elim 1 fun _ => 0) none
    have h := (((((weighted_homog_eq_of_mvpoly_poly_lem_12 c).mul (((hX (v j)).mul (hX (θ a))).pow p)).mul
      ((hX (u i)).pow b)).mul (hT.pow (p + b))).pow m)
    convert h using 1
    simp [smul_eq_mul, mul_comm]
  obtain ⟨P, hP⟩ := hB h_step_hyp_10226 ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G fun S _ _ O t y f hf => by
    have := hA hIJ matrix_eq_zero_lem_168 hR ι α β γ K s' ρ b n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) ha c hc S O t y f hf i j a
    simpa [G, aeval_rename, Function.comp_def] using pow_mem this m
  obtain ⟨P', h_step_hyp_16016, hP'⟩ := hH ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G _ P h_eq_hyp_838 hP
  refine ⟨P', h_step_hyp_16016, fun S _ _ t y D hD hF => ?_⟩
  dsimp only
  rw [hP' S t y D hD hF]
  simp [G, aeval_rename, Function.comp_def]

end PolynomialRingsNs1512

public theorem witt_subspace_eq_lem_1192 : PolynomialRingsNs1512 :=
  PolynomialRingsNs1512.schemes_curves_mem_lem_314 PolynomialRingsNs1512.schemes_curves_eq_lem_474 PolynomialRingsNs1512.polynomial_rings_eq_lem_7004
    PolynomialRingsNs1512.polynomial_rings_eq_lem_454 PolynomialRingsNs1512.mvpoly_poly_eq_lem_2014
    PolynomialRingsNs1512.witt_subspace_eq_lem_3454

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
