module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem aux_injective_lem_161 :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h]
  exact (Algebra.TensorProduct.rid L L K).injective

private theorem intermediate_field_alg_hom_eq_lem_4 :
    IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤ := by
  simp [Algebra.algebraMap_self, IntermediateField.adjoin_univ]

variable [NumberField L]

private theorem aux_lem_18082 (w : HeightOneSpectrum (𝓞 L)) : IsAbovePlaceInternal w w :=
  fun _ => Iff.rfl

theorem aux_lem_21241 : numberFieldDef_33 (g := g) := by
  intro L K _ _ _ _ m hU
  obtain ⟨c, hc, h_step_6662⟩ := hU
  refine ⟨c, hc, fun w => ?_⟩
  have hsup : (⨆ (O : ValuationSubring K)
      (_ : ∀ c' : L, algebraMap L K c' ∈ O ↔ w.valuation L c' ≤ 1)
      (_ : ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.numberFieldAlgHomDef_16 (L' := L) (K' := K) w w O)) ≤
      ((normalizedLogAbs_2 w w c : ℝ) : EReal) := by
    refine iSup₂_le fun O hO => iSup_le fun _ => sInf_le ⟨normalizedLogAbs_2 w w c, ?_, rfl⟩
    refine ⟨c, hc, ?_, rfl⟩
    exact h_step_6662 L K w O fun c' h => (hO c').2 h
  unfold intermediateFieldNumberFieldIdealDef
  refine le_trans ?_ hsup
  refine iInf_le_of_le L (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
    (iInf_le_of_le (Algebra.id L) (iInf_le_of_le K (iInf_le_of_le inferInstance
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (Algebra.id K)
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le w
    (iInf_le_of_le aux_injective_lem_161 (iInf_le_of_le intermediate_field_alg_hom_eq_lem_4
    (iInf_le_of_le (aux_lem_18082 w) le_rfl))))))))))))))

end AuxNs1953

end aux_sym_5167.aux_sym_6953
