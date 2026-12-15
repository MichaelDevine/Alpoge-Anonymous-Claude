module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.AmpleCotangent

variable {k k' : Type} [Field k] [Field k'] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_124 (f : k →+* k') {L : Type} [CommRing L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) {n : Type} (x : n → L) (p : MvPolynomial n k) :
    aeval x (map f p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext hf

def PolynomialRingsNs1216.injDef (f : k →+* k') (ω : PolynomialRingsNs1216 ρ) : PolynomialRingsNs1216 fun i => map f (ρ i) where
  M := ω.M
  g := ω.g
  c a b l := map f (ω.c a b l)
  Λ := ω.Λ
  homogeneous a b l := (ω.homogeneous a b l).map f
  unit L _ _ x hx hint b hb l hl := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    exact ω.unit L x (fun i => by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf]; exact hx i) hint b hb l hl
  polynomialRingsDef_106 L _ _ x hx hint a b hb := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have h := ω.polynomialRingsDef_106 L x (fun i => by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf]; exact hx i) hint a b hb
    simpa only [logValue, polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf] using h
  glue L _ _ x y hxy hint a b b' hb hb' := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have ht : Tangent2 ρ x y := ⟨hxy.1, fun i => by
      have h := hxy.2 i
      simp only [pderiv_map, polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf] at h
      exact h⟩
    have h := ω.glue L x y ht hint a b b' hb hb'
    simpa only [logValue, polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf] using h

theorem PolynomialRingsNs1216.polynomial_rings_eq_lem_5362 (f : k →+* k') (ω : PolynomialRingsNs1216 ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L)
    (D : L → L) : (ω.injDef f).value_2 a o x D = ω.value_2 a o x D := by
  simp only [PolynomialRingsNs1216.value_2, PolynomialRingsNs1216.injDef, polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf]

theorem PolynomialRingsNs1216.polynomial_rings_iff_lem_100 (f : k →+* k') (ω : PolynomialRingsNs1216 ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (o : Fin (r + 1)) (x : Fin (r + 1) → L) :
    (ω.injDef f).IsAbelianHeightsEqZeroPred8 o x ↔ ω.IsAbelianHeightsEqZeroPred8 o x := by
  simp only [PolynomialRingsNs1216.IsAbelianHeightsEqZeroPred8, PolynomialRingsNs1216.injDef, polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf]

end Corollaries.LogCotangent
