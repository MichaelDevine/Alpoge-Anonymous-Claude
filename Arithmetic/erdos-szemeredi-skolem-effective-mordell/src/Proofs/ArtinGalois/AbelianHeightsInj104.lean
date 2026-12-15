module
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem inj_prop_lem_104 :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h]
  exact (Algebra.TensorProduct.rid L L K).injective

private theorem artin_galois_eq_lem_9972 :
    IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤ := by
  simp [Algebra.algebraMap_self, IntermediateField.adjoin_univ]

variable [NumberField L]

private theorem artin_galois_eq_of_prime_spectrum_lem_10 (w : HeightOneSpectrum (𝓞 L)) : IsAbovePlace w w :=
  fun _ => Iff.rfl

theorem artin_galois_eq_lem_6652 : PrimeSpectrumStruct6 (g := g) := by
  intro L K _ _ _ _ m hU
  obtain ⟨c, hc, h_step_hyp_7594⟩ := hU
  refine ⟨c, hc, fun w => ?_⟩
  have hsup : (⨆ (O : ValuationSubring K)
      (_ : ∀ c' : L, algebraMap L K c' ∈ O ↔ w.valuation L c' ≤ 1)
      (_ : ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.primeSpectrumDef_46 (L' := L) (K' := K) w w O)) ≤
      ((normalizedLogAbs w w c : ℝ) : EReal) := by
    refine iSup₂_le fun O hO => iSup_le fun _ => sInf_le ⟨normalizedLogAbs w w c, ?_, rfl⟩
    refine ⟨c, hc, ?_, rfl⟩
    exact h_step_hyp_7594 L K w O fun c' h => (hO c').2 h
  unfold PrimeSpectrumInjPrimeSpectrumStruct
  refine le_trans ?_ hsup
  refine iInf_le_of_le L (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
    (iInf_le_of_le (Algebra.id L) (iInf_le_of_le K (iInf_le_of_le inferInstance
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (Algebra.id K)
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le w
    (iInf_le_of_le inj_prop_lem_104 (iInf_le_of_le artin_galois_eq_lem_9972
    (iInf_le_of_le (artin_galois_eq_of_prime_spectrum_lem_10 w) le_rfl))))))))))))))

end AbelianHeightsNs168

end Arithmetic2.AbelianHeights
