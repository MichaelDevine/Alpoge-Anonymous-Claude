import Proofs.ArtinGalois.HyperbolicMvpolyPolyAbs

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

def MvpolyPolyIdealStruct180 : Prop := ∀ (F : Type) [Field F] [CharZero F] (X : PolynomialRingsNs1224 F), (⊤ : IntermediateField ℚ F).FG →
  {x : Projectivization F (Fin (X.M + 1) → F) | X.IsWittSubspacePropPred52 x.rep ∧ ¬ ∃ (I : Ideal (MvPolynomial (Fin (X.M + 1)) F))
    (_ : I.IsPrime) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (hr : ∃ b, MvPolynomial.X b ∉ I) (n : ℕ),
      X.ideal ≤ I ∧ (∀ p ∈ I, aeval x.rep p = 0) ∧ 0 < n ∧ HasTrdeg F (PolynomialRingsNs1224.mk X.M I hI hr).SchemesCurvesStruct8 n ∧
        WittSubspaceNs904.IsArtinGaloisExistsPred154 F (PolynomialRingsNs1224.mk X.M I hI hr).SchemesCurvesStruct8}.Finite

theorem artin_galois_eq_lem_8360 (dense : WittSubspaceNs904.PolynomialRingsStruct160) (component : MvpolyPolyAbsStruct2) : MvpolyPolyIdealStruct180 := by
  intro F _ _ X hF
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, matrix_linear_mem_lem_1702, hQ, hg⟩ := component F X.M _ hinf
  obtain ⟨M, I, hI, hr⟩ := V
  obtain rfl : M = X.M := hM
  have hiff : ∀ (g : MvPolynomial (Fin (X.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ I) := by
    intro g e he
    simpa using (hg g e he).1
  have matrix_linear_exists_lem_288 : ∀ x ∈ Q, ∀ p ∈ I, aeval x.rep p = 0 := by
    intro x hx p hp
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      (hiff _ d (homogeneousComponent_isHomogeneous d p)).2 (hI p hp d) x hx
  have hle : X.ideal ≤ I := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => (hiff _ d (homogeneousComponent_isHomogeneous d p)).1
      fun x hx => (hQ hx).1.2 _ (X.homogeneous p hp d)
  obtain ⟨x, hx⟩ := (hg 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  refine (hQ hx).2 ⟨I, inferInstance, hI, hr, n, hle, matrix_linear_exists_lem_288 x hx, hn, matrix_linear_mem_lem_1702, dense F _ F hF ?_⟩
  rintro ⟨G, e, he, hG, hz⟩
  exact hG ((hiff G e he).1 fun y hy => hz y.rep ⟨y.rep_nonzero, matrix_linear_exists_lem_288 y hy⟩)

end Arithmetic2.Hyperbolic
