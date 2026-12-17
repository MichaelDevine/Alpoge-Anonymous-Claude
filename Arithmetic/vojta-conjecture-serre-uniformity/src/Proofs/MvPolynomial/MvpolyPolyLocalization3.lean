module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58

public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open Polynomial

private theorem poly_of_eval_lem {L : Type*} [Field L] [IsAlgClosed L] {g f : L[X]} (hg : g.Monic)
    (hf : ∀ α, g.eval α = 0 → f.eval α = 0) : g ∣ f ^ g.natDegree :=
  calc g = (g.roots.map fun a => X - C a).prod := (IsAlgClosed.splits g).eq_prod_roots_of_monic hg
    _ ∣ (g.roots.map fun _ => f).prod := Multiset.prod_dvd_prod_of_dvd _ _ fun a ha =>
        dvd_iff_isRoot.mpr (hf a ((mem_roots hg.ne_zero).mp ha))
    _ = f ^ Multiset.card g.roots := by simp
    _ ∣ f ^ g.natDegree := pow_dvd_pow f (card_roots' g)

theorem aux_lem_6500 : mvpolyPolyLocalizationDef_3 := by
  intro κ _ s W f hW hf S _ _ t ϑ h_step_4185
  let φ : MvPolynomial (Fin s) κ →+* AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)) := algebraMap _ _
  have hφ : Function.Injective φ := by
    change Function.Injective (algebraMap _ _)
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) κ) (FractionRing (MvPolynomial (Fin s) κ))]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) κ)) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)))).injective.comp
      (IsFractionRing.injective _ _)
  have hdvd : W.map φ ∣ (f ^ (W.map φ).natDegree).map φ := by
    rw [Polynomial.map_pow]
    refine poly_of_eval_lem (hW.map φ) fun α hα => ?_
    rw [eval_map, ← aeval_def] at hα ⊢
    exact hf α hα
  have aux_sym_3024 : f ^ (W.map φ).natDegree %ₘ W = 0 := by
    apply Polynomial.map_injective φ hφ
    rw [Polynomial.map_modByMonic φ hW, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hW.map φ)]
    exact hdvd
  obtain ⟨q, hq⟩ := (modByMonic_eq_zero_iff_dvd hW).mp aux_sym_3024
  have h := congrArg (Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom ϑ) hq
  rw [eval₂_pow, eval₂_mul, h_step_4185, zero_mul] at h
  exact eq_zero_of_pow_eq_zero h
