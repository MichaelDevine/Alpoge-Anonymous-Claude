module
public import Proofs.IntermediateField.IntermediateFieldLocalizationAlgHom

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

private theorem alg_hom_mem_lem_5 {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {aux_sym_10735 : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)} (c : F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (localizationDef_14 F d)
      (Φ (algebraMap F (MvPowerSeries T F) c)) ∈ intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (localizationDef_14 F d)]
  exact IntermediateField.algebraMap_mem _ _

private theorem alg_hom_aeval_mem_of_mvpoly_lem {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {aux_sym_10735 : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)}
    (hw : ∀ i, algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (localizationDef_14 F d)
      (Φ (w i)) ∈ intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (P : MvPolynomial ι F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (localizationDef_14 F d)
      (Φ (aeval w P)) ∈ intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact alg_hom_mem_lem_5 a
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, aeval_X]
    exact mul_mem hp (hw i)

theorem alg_hom_eq_lem_253 {ι T F : Type} [Field F] {r d : ℕ} {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l)
    (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_6692 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f)) :
    ∃ ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735,
      ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f) := by
  set A := MvPowerSeries (Fin d) (AlgebraicClosure F)
  set M := localizationDef_14 F d
  have hmem : ∀ i, algebraMap A M (Φ (w i)) ∈ intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := by
    intro i
    rcases hcov i with rfl | ⟨l, rfl⟩
    · rw [h_step_9057]
      exact alg_hom_mem_lem_5 _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hreg : ∀ f : subalgebraDef_28 x w, algebraMap A M (Φ f) ∈ intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := by
    rintro ⟨f, G, H, hH, hGH⟩
    have h_step_34586 : algebraMap A M (Φ (aeval w H)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A M)]
      intro h0
      have hc := h_step_6692 (aeval w H)
      rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
        at hc
      apply hH
      rw [← eval_eq_of_mvpoly_aeval_lem hw0 (f := aeval w H) (G := H) (H := 1)
        (by simp), hc, zero_mul]
    have hq : algebraMap A M (Φ f) =
        algebraMap A M (Φ (aeval w G)) / algebraMap A M (Φ (aeval w H)) := by
      rw [eq_div_iff h_step_34586, ← map_mul, ← map_mul, hGH]
    change algebraMap A M (Φ f) ∈ _
    rw [hq]
    exact div_mem (alg_hom_aeval_mem_of_mvpoly_lem hmem G) (alg_hom_aeval_mem_of_mvpoly_lem hmem H)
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

end AuxNs3019.AuxNs4389
