import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs900

theorem witt_mvpoly_poly_prop_lem_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (wittSubspaceDef_466 K n f).toRingHom (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) = threeSiteGhzOrWittVar p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · simp only [wittSubspaceDef_466, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem combinatorics_graph_eq_lem_32 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (wittSubspaceDef_466 K n f).toRingHom (WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, wittSubspaceDef_466]

end WittSubspaceNs900

theorem mvpoly_poly_abs_eq_lem_26 : IsWittMvpolyPolyEqPred6 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, WittSubspaceNs900.combinatorics_graph_eq_lem_32]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, WittSubspaceNs900.witt_mvpoly_poly_prop_lem_12]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
