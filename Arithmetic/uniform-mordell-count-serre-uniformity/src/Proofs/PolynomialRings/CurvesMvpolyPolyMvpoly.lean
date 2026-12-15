module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace PolynomialRingsNs2114

variable {E M : Type} [CommRing E]

def mvpolyPolyMvpolyDef_44 (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem coeff_eq_of_mvpoly_poly_lem_316 (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (mvpolyPolyMvpolyDef_44 D p).coeff β = D (p.coeff β) := by
  classical
  unfold mvpolyPolyMvpolyDef_44
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem mvpoly_poly_eq_lem_868 {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (mvpolyPolyMvpolyDef_44 D p) = mvpolyPolyMvpolyDef_44 D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, coeff_eq_of_mvpoly_poly_lem_316 _ hD, coeff_eq_of_mvpoly_poly_lem_316 _ hD', MvPolynomial.coeff_map, h]

theorem mvpoly_poly_eq_lem_1922 [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (mvpolyPolySuppDef_60 D p) = mvpolyPolySuppDef_60 D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * mvpolyPolyMvpolyDef_44 (D i) p) =
    ∑ i, MvPolynomial.X i * mvpolyPolyMvpolyDef_44 (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, mvpoly_poly_eq_lem_868 _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def mvpolyPolyDef_888 (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := mvpolyPolyMvpolyDef_44 D
      map_add' := fun p q => by
        ext β
        simp [coeff_eq_of_mvpoly_poly_lem_316]
      map_smul' := fun r p => by
        ext β
        simp [coeff_eq_of_mvpoly_poly_lem_316] }
    (fun p q => by
      classical
      ext β
      change (mvpolyPolyMvpolyDef_44 D (p * q)).coeff β = (p * mvpolyPolyMvpolyDef_44 D q + q * mvpolyPolyMvpolyDef_44 D p).coeff β
      rw [coeff_eq_of_mvpoly_poly_lem_316 _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, coeff_eq_of_mvpoly_poly_lem_316 _ (map_zero D), coeff_eq_of_mvpoly_poly_lem_316 _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end PolynomialRingsNs2114

open PolynomialRingsNs2114 in
theorem mvpoly_poly_sum_eq_lem_14 : PolynomialRingsNs2114 := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • mvpolyPolyDef_888 (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => mvpolyPolySuppDef_60 (fun i => D i) g + f * g)^[n] 1) =
        (fun g => mvpolyPolySuppDef_60 (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          mvpoly_poly_eq_lem_1922 _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [mvpolyPolyDef_18, PowerSeries.coeff_mk, map_rat_smul, key]

end Corollaries.Curves
