import Proofs.NumberField.NumberFieldMvpolyPolyLe47
import Proofs.WittVector.WittNumberFieldMvpoly42

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349

private theorem aux_le_lem_1580 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  unfold aux_sym_2211
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem of_number_field_mvpoly_lem {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* AuxNs265 p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : AuxNs6769 a N G) :
    AuxNs781 a N (wittNumberFieldMvpolyDef_8 σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [wittNumberFieldMvpolyDef_8, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [wittNumberFieldMvpolyDef_8, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map aux_decl_983

theorem aux_lem_22943 : auxDef_7327 := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, h_step_20940, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, h_step_26162, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero h_step_20940 h_step_26162, ?_, fun p _ σ hu hp => ?_⟩
  · have := aux_le_lem_1580 E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, of_number_field_mvpoly_lem σ hD.form, (hD.data.aux_sym_6910.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem aux_lem_29220 : auxDef_5118 auxDef_9253 :=
  aux_lem_22943 _ _ aux_lem_23625 aux_lem_24557

end aux_sym_5167.aux_sym_10058
