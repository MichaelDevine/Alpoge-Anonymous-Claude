module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs854
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_326 {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (hσ : Homogeneous2 σ) :
    Homogeneous2 (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def core_arithmetic_prop_of_inj_lem (ω : PolynomialRingsNs1216 ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : PolynomialRingsNs1216 (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  polynomialRingsDef_106 L _ _ x hx := ω.polynomialRingsDef_106 L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_848 {ω : PolynomialRingsNs1216 ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (core_arithmetic_prop_of_inj_lem ω σ).IsAbelianHeightsEqZeroPred8 o x) : ω.IsAbelianHeightsEqZeroPred8 o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_426 {ω : PolynomialRingsNs1216 ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.IsMvpolyPolySumExistsPred) :
    (core_arithmetic_prop_of_inj_lem ω σ).IsMvpolyPolySumExistsPred :=
  fun L _ _ o x hx D hD => h L o x (polynomial_rings_prop_of_mvpoly_poly_lem_848 hx) D hD

theorem convex_measure_prop_lem_1718 {ω : PolynomialRingsNs1216 ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.Closed2) :
    (core_arithmetic_prop_of_inj_lem ω σ).Closed2 :=
  fun L _ _ o x hx a D D' => h L o x (polynomial_rings_prop_of_mvpoly_poly_lem_848 hx) a D D'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_956 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : PolynomialRingsNs1216 ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : PolynomialRingsNs1504 g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, Sized2 g θ (σ i)) :
    PolynomialRingsNs1504 g θ (Sum.elim ρ σ) (core_arithmetic_prop_of_inj_lem ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, core_arithmetic_eq_lem_23628, ?_, h_dvd_hyp_98⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end Corollaries.LogCotangent.PolynomialRingsNs854
