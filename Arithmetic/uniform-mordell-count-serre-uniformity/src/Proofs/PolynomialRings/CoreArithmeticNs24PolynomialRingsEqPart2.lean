module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs594

theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {K F ι : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, polynomial_rings_eq_of_mvpoly_poly_lem_142]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, polynomial_rings_eq_lem_4206 z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, polynomial_rings_eq_of_mvpoly_poly_lem_142, hφ]

theorem core_arithmetic_eq_lem_14718 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
    exact z.φ.map_one
  · rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
    exact z.φ.map_zero

end PolynomialRingsNs594

open PolynomialRingsNs594 in
theorem polynomial_rings_eq_lem_278 : IsMvpolyPolyMemPred4 := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' core_arithmetic_eq_lem_15176 hx hA s l
  have hT : Tangent2 ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, core_arithmetic_eq_lem_14718]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, polynomial_rings_eq_lem_4206 z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, polynomial_rings_eq_lem_4206 z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← polynomial_rings_eq_lem_4206 z (hA s l), ← polynomial_rings_eq_lem_4206 z, (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ core_arithmetic_eq_lem_15176 hT) s) l).symm

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
