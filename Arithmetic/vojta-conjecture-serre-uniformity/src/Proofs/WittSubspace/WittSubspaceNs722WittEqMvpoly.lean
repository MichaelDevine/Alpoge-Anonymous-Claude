import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly16

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs40

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_eq_of_mvpoly_lem_62 {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : CoreArithmeticNs16 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : CoreArithmeticNs16 K (fun _ : Fin d => n) →+* K)
        (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem witt_eq_of_mvpoly_lem_36 {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end WittSubspaceNs40

open WittSubspaceNs40 in
theorem witt_eq_lem_180 : IsWittMvpolyPolyLePred14 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_eq_of_mvpoly_lem_62]
    exact witt_eq_of_mvpoly_lem_36 (fun i => witt_eq_lem_228 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff, ArtinGaloisNs1088.map,
    WittVector.map_coeff, wittMvpolyDef_16, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff, map_pow, hj]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
