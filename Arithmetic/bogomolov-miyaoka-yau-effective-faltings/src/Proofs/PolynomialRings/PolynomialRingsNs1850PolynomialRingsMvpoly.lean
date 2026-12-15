module
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2

@[expose] public section

namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_494 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (h_step_hyp_58122 : PolynomialRingsNs10.IsMvpolyPolyExistsPred G) (E : ArtinGaloisNs758)
    {ι κ : Type} (W : ι → E.K) (polynomial_rings_exists_lem_236 : E.τ → ι) (hτ : W ∘ polynomial_rings_exists_lem_236 = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, AlgOfSize (EffectiveForm.coreArithmeticDef_2228 G m) E.y (W l))
    (ha : ∀ j, AlgOfSize (EffectiveForm.coreArithmeticDef_2228 G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : Bounded2 (EffectiveForm.coreArithmeticDef_2228 G m) A) (h_ne_zero_hyp_1368 : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : Specialises (Sum.elim W a) (Sum.elim x b))
    (artin_galois_exists_of_submodule_matrix_lem : ¬ Exceptional (G (EffectiveForm.coreArithmeticDef_938 G m)) (x ∘ polynomial_rings_exists_lem_236)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ polynomial_rings_exists_lem_236) = E.y := hτ
  have sumDef_588 : ∀ l, AlgOfSize (EffectiveForm.coreArithmeticDef_2228 G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have coeff_ne_zero_of_val_lem : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_55882⟩ := h_step_hyp_58122 E (EffectiveForm.coreArithmeticDef_2228 G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ polynomial_rings_exists_lem_236)
    (rename Sum.inr A) hτ' sumDef_588 (Bounded2.rename Sum.inr hA) coeff_ne_zero_of_val_lem
  have witt_subspace_eq_zero_lem_174 : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : EffectiveForm.coreArithmeticDef_2228 G m ≤ EffectiveForm.coreArithmeticDef_938 G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h_le_hyp_14222 : G (EffectiveForm.coreArithmeticDef_2228 G m) ≤ G (EffectiveForm.coreArithmeticDef_938 G m) := h_step_hyp_55074.1 hle
  exact artin_galois_exists_of_submodule_matrix_lem ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686.mono h_le_hyp_14222, h_step_hyp_55882 F (Sum.elim x b) hspec witt_subspace_eq_zero_lem_174⟩

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
