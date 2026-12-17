module

public import Proofs.General.AuxExistsLemmas3
public import Proofs.General.AuxLeLemmas130
public import Proofs.Prime.CoprimeLt
public import Proofs.Prime.PrimeFinsetCard5
public import Proofs.Finset.FinsetCardLe16
public import Proofs.Computability.Computable123
public import Proofs.Finset.FinsetCardLe15
public import Proofs.Measure.MeasurableMeasureIntegrable59
public import Proofs.Measure.MeasurableMeasureIntegrableLe24
public import Proofs.Finset.FinsetCard26
public import Proofs.Prime.PrimeFinsetCard3
public import Proofs.General.ProdSubset
public import Proofs.Prime.PrimeFinsetCardLt
public import Proofs.Prime.PrimeCoprimeFinset6
public import Proofs.General.AuxLeLemmas129
public import Proofs.General.CardLe12
public import Proofs.Measure.MeasureFinsetSumIff
public import Proofs.Complex.ComplexFinsetSum2
public import Proofs.Finset.FinsetCardProd7
public import Proofs.General.AuxLeLemmas132
public import Proofs.Prime.PrimeFinsetFinsuppEq8
public import Proofs.Prime.PrimeFinsetCardIff
public import Proofs.Measure.MeasureEnnrealFinsetEq2
public import Proofs.Measure.MeasurableMeasureEnnrealLe
public import Proofs.Measure.MeasurableMeasureIntegral63
public import Proofs.Weierstrass.WeierstrassComplexFinset3
public import Proofs.Prime.CoprimeLogFinsetLt
public import Proofs.Prime.CoprimeFinsetCardLt

public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

theorem aux_lem_729 : auxDef_2299 :=
  aux_lem_11843 aux_lem_8448 aux_lem_910
    aux_lem_16047 aux_lem_18511 aux_lem_27965 aux_lem_32760
    aux_lem_27866 aux_lem_4884

theorem aux_lem_30619 : auxDef_5903 :=
  aux_lem_27449 aux_lem_729 aux_lem_32760 aux_lem_21864
    aux_lem_14812 aux_lem_11221

theorem aux_lem_29071 : auxDef_12151 :=
  aux_lem_3291 aux_lem_729 aux_lem_30619
    aux_lem_32637 aux_lem_11080

theorem aux_lem_19396 : auxDef_9931 :=
  aux_lem_32175 aux_lem_729 aux_lem_22807
    aux_lem_956 aux_lem_17338 aux_lem_26266 aux_lem_6842
    aux_lem_10088 aux_lem_10613 aux_lem_6184
    aux_lem_24312 aux_lem_31286 aux_lem_19590

theorem aux_lem_7739 : auxDef_12561 :=
  aux_lem_25724 aux_lem_729

theorem aux_lem_13650 : auxDef_7423 :=
  aux_lem_10418 aux_lem_30619

theorem aux_lem_31416 : auxDef_13588 := aux_lem_21238 aux_lem_29071

theorem aux_lem_21555 : auxDef_5034 := aux_lem_6338 aux_lem_19396

theorem aux_lem_7809 : computableDef_93 := aux_lem_7392

theorem computable_exists_lem_7 (hA : computableDef_115)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ coprimeFinsetCardDef_2 C) :
    (∃ D, Computable D ∧ finsetCardDef_65 D) ∧ (∃ D, Computable D ∧ finsetCardDef_76 D) ∧
      (∃ D, Computable D ∧ finsetCardDef_82 D) ∧ (∃ D, Computable D ∧ finsetCardDef_67 D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := aux_lem_7809 K C hK hC
  exact ⟨⟨_, h₁, aux_lem_729 K C hK' hC'⟩,
    ⟨_, h₂, aux_lem_30619 K C hK' hC'⟩, ⟨_, h₃, aux_lem_29071 K C hK' hC'⟩,
    ⟨_, h₄, aux_lem_19396 K C hK' hC'⟩⟩

theorem aux_lem_8313 (h : finsetCardDef_49) : aux_decl_844 := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, of_finset_card_lem_7 hε hC⟩

theorem aux_lem_9721 (C : ℕ → ℕ) (h : finsetCardDef_65 C) :
    auxDef_907 fun n => max (C n) 2 := fun n => by
  simpa using of_finset_card_lem_7 (by positivity) (h n)

theorem aux_lem_21558 (h : finsetCardDef_22) : aux_decl_844 := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, of_finset_card_lem_6 hC⟩

theorem aux_iff_lem_1535 (hC : finsetCardDef_9) : finsetCardDef_49 ↔ aux_decl_844 :=
  ⟨aux_lem_8313, fun hA => aux_lem_7739 hA hC⟩

theorem aux_iff_lem_1212 (hC : finsetCardDef_9) : finsetCardDef_22 ↔ aux_decl_844 :=
  ⟨aux_lem_21558, fun hA => aux_lem_31416 hA hC⟩

theorem aux_le_lem_8893 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < measureDef_10 σ ∧ measureDef_10 σ ≤ 1 :=
  ⟨(aux_lem_22807 σ hσ).2.1, (aux_lem_22807 σ hσ).2.2.1⟩

theorem aux_lem_21843 : auxDef_436 :=
  aux_lem_24312 aux_lem_22807 aux_lem_956
    (aux_lem_10088 aux_lem_17338 aux_lem_26266 aux_lem_6842)
    aux_lem_6842 aux_lem_10613 aux_lem_6184

theorem aux_lem_12204 : finsetCardDef_50 := aux_lem_21864 aux_lem_32760

end AuxNs3019.AuxNs2509
