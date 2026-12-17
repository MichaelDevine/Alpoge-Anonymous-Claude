import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6206

theorem ring (hP : numberFieldPlaceDef_5) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have aux_sym_8036 := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ aux_sym_8036
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient aux_sym_8036
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem aux_sym_124 (h_step_14129 : AuxNs6899) (h_step_17875 : AuxNs4317) (h_step_16280 : AuxNs5301) (M : AuxNs400) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : auxDef_11259 M.F M.K g) : finrankRingHomAlgHomDef M.K g w := by
  obtain ⟨Γ⟩ := h_step_14129 M
  obtain ⟨-, -, -, hconst, -⟩ := h_step_17875 M Γ
  obtain ⟨hgen, φ, hφ, aux_sym_8921⟩ := h_step_16280 M Γ g hg
  refine ⟨Γ.V, M.auxDef_206, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.aux_sym_1139, ?_, hgen, ?_, aux_sym_8921⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end AuxNs6206

theorem AuxNs6206 : auxDef_4163 := by
  intro aux_sym_9179 h_step_14129 h_step_17875 h_step_16280 h_step_47516 F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨h_step_14422, hfin⟩ := AuxNs6206.ring h_step_47516 F w O hO
  refine ⟨⟨h_step_14422, hfin⟩, fun hA hg => ?_⟩
  have h_step_55675 : auxDef_3164 F K := (((aux_sym_9179 F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact AuxNs6206.aux_sym_124 h_step_14129 h_step_17875 h_step_16280
    { O := O, F := F, K := K, function := h_step_55675, aux_sym_10633 := 𝒜, atlas := hA } g w.1 hw hg

end aux_sym_5167.AuxNs2369
