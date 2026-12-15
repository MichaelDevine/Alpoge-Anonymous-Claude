import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758Part3
import Proofs.ArtinGalois.ArtinGaloisNs2960SymbolsMvpolyPolySupp

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace LinearRecurrenceNs88

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_le_lem_46 P Q
  have h' : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 P + Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48
    omega
  exact h.trans h'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_le_lem_272 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end LinearRecurrenceNs88

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
