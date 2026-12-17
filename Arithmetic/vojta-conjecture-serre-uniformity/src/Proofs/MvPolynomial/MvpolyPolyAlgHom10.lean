import Proofs.NumberField.NumberFieldMvpolyPoly29
import Proofs.NumberField.NumberFieldDerivationMvpolyEq3

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.NumberFieldDerivationNs2

theorem aux_lem_1739 (hg : AuxNs4162) : mvpolyAlgHomAevalDef_31 := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' h_step_43419 hT aux_sym_2099 h_step_30850 hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, aux_sym_8036⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, mvpolyPolyEvalDef_14 (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    aux_sym_8036 l (by rw [AuxNs1544.aux_sym_271, h, div_zero])
  have hx' : (fun l => mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 (𝒮.A l) /
      mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 (aux_decl_544 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [mvpoly_aeval_lem_29 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ h_step_43419 𝒮.W _ hT 𝒮.monic aux_sym_2099 h_step_30850 hgen t ϑ hW
    rw [mvpoly_aeval_lem_29 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [aux_sym_636]
    have h := hg F γ (Fin s) K S' c _ h_step_43419 𝒮.W _ hT 𝒮.monic aux_sym_2099 h_step_30850 hgen t ϑ hW
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [AuxNs1544.aux_sym_271, div_eq_iff (hBs (.inl (e j))), mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, sub_eq_zero.1 h]
    simp [aux_sym_636, mul_comm]
end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
