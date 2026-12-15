module
public import Proofs.PolynomialRings.PolynomialRingsNs284PointPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def polynomialRingsDef_1166 (ω : PolynomialRingsNs1216 ρ) : PolynomialRingsNs1216 (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := mvpolyPolyDef_1274 ω.Λ
  homogeneous := coeff_prop_of_card_lem ω
  unit := polynomial_rings_ne_zero_lem_166 ω
  polynomialRingsDef_106 := coeff_eq_zero_of_card_lem ω
  glue := polynomial_rings_prop_lem_78 ω

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem abs_eq_lem_1554 (hρ : Homogeneous2 ρ) : Homogeneous2 (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem mvpoly_poly_eq_lem_240 {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × CoreArithmeticNs1836 S) : aeval (schemesCurvesDef_318 z c) (Y p : MvPolynomial _ k) = z p.1 * suppCoeffDef c p.2 := by
  simp [Y, schemesCurvesDef_318]

theorem polynomial_rings_eq_zero_lem_446 {F : Type} [Field F] [Algebra k F] (hρ : Homogeneous2 ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : PolynomialRingsNs1582 S r ι) :
    aeval (schemesCurvesDef_318 z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, mvpoly_poly_eq_lem_240]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : schemesCurvesDef_318 z c ∘ (fun m => abelianHeightsDef_4 S r (m, κ)) = suppCoeffDef c κ • z := by
      funext m
      simp [schemesCurvesDef_318, mul_comm]
    rw [hf, polynomial_rings_eq_of_mvpoly_poly_lem_662 he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, mvpolyPolyAbsDef_2, suppCoeffDef]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, mvpolyPolyAbsDef_2, suppCoeffDef]
      ring
    · simp [eqns, mvpolyPolyAbsDef_2, suppCoeffDef]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem polynomial_rings_prop_lem_1472 {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : Interior Λ z) (c : S → F) : Interior (mvpolyPolyDef_1274 Λ) (schemesCurvesDef_318 z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨abelianHeightsDef_4 S r (o, none), ?_, by simpa [schemesCurvesDef_318, suppCoeffDef] using ho⟩
  ext j
  simp [mvpolyPolyDef_1274, hΛ]

end Corollaries.LogCotangent.PolynomialRingsNs284
