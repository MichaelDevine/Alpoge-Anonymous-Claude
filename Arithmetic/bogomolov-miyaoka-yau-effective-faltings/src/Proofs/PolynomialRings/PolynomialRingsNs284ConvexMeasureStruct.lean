module
public import Proofs.PolynomialRings.PolynomialRingsNs284CoreArithmeticNs1836
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev ConvexMeasureStruct (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def mvpolyPolyCoeffDef_34 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : ConvexMeasureStruct σ) : F := (σ s.1).coeff s.2

def mvpolyPolySuppDef_44 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (ConvexMeasureStruct σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def mvpolyPolyAbsDef (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (ConvexMeasureStruct σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, mvpolyPolySuppDef_44 σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_418 {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : Homogeneous2 σ) :
    Homogeneous2 (mvpolyPolyAbsDef k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [mvpolyPolyAbsDef, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (abelianHeightsDef_4 _ r (l, mvpolyPolySuppDef_44 σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (abelianHeightsDef_4 _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [IsPolyCoeffNatDegLePred6] using this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1170 [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (schemesCurvesDef_318 z (mvpolyPolyCoeffDef_34 σ)) (mvpolyPolyAbsDef k σ p) = z p.1 * aeval z (σ p.2) := by
  have core_arithmetic_eq_lem_15176 : ∀ α ∈ (σ p.2).support, suppCoeffDef (mvpolyPolyCoeffDef_34 σ) (mvpolyPolySuppDef_44 σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [mvpolyPolySuppDef_44, h1, suppCoeffDef]
    · simp [mvpolyPolySuppDef_44, hα, h1, suppCoeffDef, mvpolyPolyCoeffDef_34]
  have hnone : suppCoeffDef (mvpolyPolyCoeffDef_34 σ) (none : CoreArithmeticNs1836 (ConvexMeasureStruct σ)) = 1 := rfl
  simp only [mvpolyPolyAbsDef, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [schemesCurvesDef_318, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [core_arithmetic_eq_lem_15176 α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_20 {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (ConvexMeasureStruct σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (abelianHeightsDef_4 _ r (o, none)) = 1)
    (hc : ∀ s, x (abelianHeightsDef_4 _ r (o, some (s, 0))) = algebraMap F K (mvpolyPolyCoeffDef_34 σ s))
    (hx : ∀ i, aeval x (mvpolyPolyAbsDef k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (abelianHeightsDef_4 _ r (l, none))) (σ i) = 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ α ∈ (σ i).support, x (abelianHeightsDef_4 _ r (o, mvpolyPolySuppDef_44 σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [mvpolyPolySuppDef_44, h1, ho]
    · simp [mvpolyPolySuppDef_44, hα, h1, hc, mvpolyPolyCoeffDef_34]
  have h := hx i
  simp only [mvpolyPolyAbsDef, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [core_arithmetic_eq_lem_15176 α hα]

end Corollaries.LogCotangent.PolynomialRingsNs284
