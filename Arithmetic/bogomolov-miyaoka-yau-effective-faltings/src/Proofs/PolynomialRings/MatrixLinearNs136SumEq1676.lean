import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.WittSubspace.TensorLiouvilleTellNsPointArtinGaloisMem

noncomputable section

namespace Arithmetic2.MatrixLinearNs136
namespace PolynomialRingsNs130

open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24

theorem sum_eq_lem_1676 {K F σ : Type} [Field K] [Field F] [Fintype σ] (z : CoreArithmeticNs62 K F) (a d : σ → K)
    (ha : ∀ i, a i ∈ z.A) (hd : ∀ i, d i ∈ z.A) : z.val (∑ i, a i * d i) = ∑ i, z.val (a i) * z.val (d i) := by
  have h := PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z (Sum.elim a d) (Sum.elim (fun i => z.val (a i)) fun i => z.val (d i))
    (fun i => by rcases i with i | i <;> exact ⟨by simp [ha, hd], by simp⟩)
    (∑ i, X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (σ ⊕ σ) ℤ)
  simpa using h.2

theorem artin_galois_eq_lem_8608 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : AlgOfSize g y x) : AlgOfSize g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H = aeval (φ ∘ fun o : Option τ => o.elim x y) H :=
        congrArg (fun s => aeval s H) (funext fun o => by cases o <;> rfl)
    _ = 0 := by rw [← PolynomialRingsNs594.polynomial_rings_eq_of_mvpoly_poly_lem_142, hz, map_zero]

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  simp [Nat.one_le_two_pow]

end PolynomialRingsNs130
end Arithmetic2.MatrixLinearNs136
