module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisStruct652

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

private theorem artin_galois_mem_lem_148 {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {wittSubspaceDef_1026 : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)} (c : F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (ArtinGaloisStruct652 F d)
      (Φ (algebraMap F (MvPowerSeries T F) c)) ∈ artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (ArtinGaloisStruct652 F d)]
  exact IntermediateField.algebraMap_mem _ _

private theorem artin_galois_mem_of_mvpoly_poly_lem_108 {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {wittSubspaceDef_1026 : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)}
    (hw : ∀ i, algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (ArtinGaloisStruct652 F d)
      (Φ (w i)) ∈ artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (P : MvPolynomial ι F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (ArtinGaloisStruct652 F d)
      (Φ (aeval w P)) ∈ artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact artin_galois_mem_lem_148 a
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, aeval_X]
    exact mul_mem hp (hw i)

theorem artin_galois_prop_lem_1972 {ι T F : Type} [Field F] {r d : ℕ} {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l)
    (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_hyp_7622 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f)) :
    ∃ ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026,
      ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f) := by
  set A := MvPowerSeries (Fin d) (AlgebraicClosure F)
  set M := ArtinGaloisStruct652 F d
  have hmem : ∀ i, algebraMap A M (Φ (w i)) ∈ artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := by
    intro i
    rcases hcov i with rfl | ⟨l, rfl⟩
    · rw [h_step_hyp_10294]
      exact artin_galois_mem_lem_148 _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hreg : ∀ f : polynomialRingsDef_1004 x w, algebraMap A M (Φ f) ∈ artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := by
    rintro ⟨f, G, H, hH, hGH⟩
    have h_step_hyp_39146 : algebraMap A M (Φ (aeval w H)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A M)]
      intro h0
      have hc := h_step_hyp_7622 (aeval w H)
      rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
        at hc
      apply hH
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1286 hw0 (f := aeval w H) (G := H) (H := 1)
        (by simp), hc, zero_mul]
    have hq : algebraMap A M (Φ f) =
        algebraMap A M (Φ (aeval w G)) / algebraMap A M (Φ (aeval w H)) := by
      rw [eq_div_iff h_step_hyp_39146, ← map_mul, ← map_mul, hGH]
    change algebraMap A M (Φ f) ∈ _
    rw [hq]
    exact div_mem (artin_galois_mem_of_mvpoly_poly_lem_108 hmem G) (artin_galois_mem_of_mvpoly_poly_lem_108 hmem H)
  refine ⟨{ toFun := fun f => ⟨algebraMap A M (Φ f), hreg f⟩
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun f => rfl⟩
  · ext; simp
  · intro f g; ext; simp
  · ext; simp
  · intro f g; ext; simp
  · intro c; ext
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply]
    rfl

end Corollaries.GeneratedCotangent
