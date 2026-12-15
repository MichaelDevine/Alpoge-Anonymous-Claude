import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial

private lemma witt_subspace_eq_of_mvpoly_poly_lem_66 {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_rings_eq_lem_1874 : MvpolyPolyStruct404 := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact witt_subspace_eq_of_mvpoly_poly_lem_66 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => witt_subspace_eq_of_mvpoly_poly_lem_66 j c P⟩
  have zmodDef_48 : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [Arithmetic2.V.CoreArithmeticNs62.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => zmodDef_48 (c k) (hc k)
  rw [hcomp, zmodDef_48 _ hmem, ← witt_subspace_eq_of_mvpoly_poly_lem_66 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
