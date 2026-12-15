module
public import Proofs.PolynomialRings.GeneratedCotangentDerivEqMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}
  (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
include hx hw0 h_mem_hyp_3222 hw

omit [Fintype ι] hx hw0 h_mem_hyp_3222 hw in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_880 (p : MvPolynomial (Fin (r + 1)) k) :
    PolynomialRingsNs314 x w (aeval (fun l => w (wittSubspaceDef_1026 l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact schemes_curves_eq_lem_3922 _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l))

theorem polynomial_rings_prop_lem_1028 (a : Fin ω.g) (t : T) :
    PolynomialRingsNs314 x w (derivSumDef_6 ω o w wittSubspaceDef_1026 a t) := by
  rw [← polynomial_rings_iff_lem_302]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_880 (x := x) (w := w) wittSubspaceDef_1026 _
  · exact PolynomialRingsNs314.mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw (polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)) t

theorem polynomial_rings_prop_lem_814 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    PolynomialRingsNs314 x w (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I) := by
  let M : Matrix (Fin n) (Fin n) (polynomialRingsDef_1004 x w) := Matrix.of fun i j =>
    ⟨derivSumDef_6 ω o w wittSubspaceDef_1026 (I i) (ν j), polynomial_rings_prop_lem_1028 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 (I i) (ν j)⟩
  have h : matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I = (polynomialRingsDef_1004 x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← polynomial_rings_iff_lem_302]
  exact SetLike.coe_mem _

theorem polynomial_rings_prop_lem_532 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀) ≠ 0) :
    PolynomialRingsNs314 x w (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ I) :=
  (polynomial_rings_prop_lem_814 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 ν I).mul
    ((polynomial_rings_prop_lem_814 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 ν I₀).core_arithmetic_eq_lem_90 hw0 h₀)

end Corollaries.GeneratedCotangent
