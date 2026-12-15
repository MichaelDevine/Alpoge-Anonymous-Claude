import Proofs.WittSubspace.ArtinGaloisNs1054SumEqZero
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1054.Choice
open MvPolynomial Finset

def polynomialRingsDef_638 {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem inj_eq_lem_82 (k r : ℕ) : Function.Injective (polynomialRingsDef_638 (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [polynomialRingsDef_638] at this
  exact Fin.ext this

def IsMvpolyPolySumLePred2 (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (polynomialRingsDef_638 f) (c f)

theorem mvpoly_poly_coeff_le_lem_140 (k r : ℕ) (B : ℤ) : #(IsMvpolyPolySumLePred2 k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold IsMvpolyPolySumLePred2
  refine card_image_le.trans ?_
  simp

theorem polynomial_rings_mem_of_mvpoly_poly_lem_96 {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ IsMvpolyPolySumLePred2 k r B := by
  classical
  unfold IsMvpolyPolySumLePred2
  refine mem_image.2 ⟨fun f => P.coeff (polynomialRingsDef_638 f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (polynomialRingsDef_638 (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [polynomialRingsDef_638]
  show ∑ f, monomial (polynomialRingsDef_638 f) (P.coeff (polynomialRingsDef_638 f)) = P
  calc ∑ f, monomial (polynomialRingsDef_638 f) (P.coeff (polynomialRingsDef_638 f))
      = ∑ s ∈ univ.image (polynomialRingsDef_638 (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            inj_eq_lem_82 k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end ExplicitBounds.ArtinGaloisNs1054.Choice
