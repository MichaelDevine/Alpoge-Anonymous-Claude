module
public import Proofs.AbelianHeights.PolynomialRingsNs1982WittSubspaceEq
public import Proofs.ArtinGalois.ArtinGaloisNs2394FinrankProdExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs14

theorem poly_nat_deg_ne_zero_of_mvpoly_lem {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {matrixDef_32 : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : PolynomialRingsNs1488 matrixDef_32 R)
    (h_mem_hyp_4110 : ∃ k, aeval t (R.coeff k) ≠ 0) (h_step_hyp_58844 : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ matrixDef_32 ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := h_mem_hyp_4110
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact h_step_hyp_58844

end ArtinGaloisNs14

theorem artin_galois_exists_of_mvpoly_poly_lem_40 {G : ℕ → ℕ} (h_step_hyp_3308 : Lang.AbelianHeightsNs158 G) {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r matrixDef_32 : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, PolynomialRingsNs1488 matrixDef_32 (R l))
    (h_mem_hyp_4110 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (h_step_hyp_58844 : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * matrixDef_32 ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G matrixDef_32 * (1 + ∑ q, AbcStatement.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, IsPolyCoeffNatDegLePred6⟩ := finrank_prod_exists_of_poly_nat_deg_lem F₁ e (fun _ => matrixDef_32) fun l =>
    ArtinGaloisNs14.poly_nat_deg_ne_zero_of_mvpoly_lem F₁ t (e l) (R l) (hRb l) (h_mem_hyp_4110 l) (h_step_hyp_58844 l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have h_eq_hyp_7622 : ∀ l, AbcStatement.ht (y l) ≤ G matrixDef_32 * (1 + ∑ q, AbcStatement.ht (t q)) := by
    intro l
    have h := h_step_hyp_3308 matrixDef_32 F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, PolynomialRingsNs1982.witt_subspace_eq_lem_1570] using h
    · obtain ⟨k, hk⟩ := h_mem_hyp_4110 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact h_step_hyp_58844 l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using IsPolyCoeffNatDegLePred6
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, AbcStatement.ht (y l) := PolynomialRingsNs1982.log_height_finrank_sum_le_lem_10 y
      _ ≤ finrank ℚ F' * ((r + 1) * (G matrixDef_32 * (1 + ∑ q, AbcStatement.ht (t q)))) := by
        gcongr
        calc ∑ l, AbcStatement.ht (y l) ≤ ∑ _l : Fin (r + 1), (G matrixDef_32 * (1 + ∑ q, AbcStatement.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => h_eq_hyp_7622 l
          _ = _ := by simp

end Corollaries.LogCotangent.ArtinGaloisNs2394
