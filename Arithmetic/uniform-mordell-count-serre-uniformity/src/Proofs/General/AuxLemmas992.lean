module
public import Proofs.General.AuxLemmas974
public import Proofs.Metric.ComplexDistNorm4
public import Proofs.NumberField.NumberFieldLogFinsetLe2
public import Proofs.NumberField.NumberFieldPlaceValuationIff11
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq28
public import Proofs.Complex.ComplexMod9
public import Proofs.Polynomial.PolyMultisetNe
public import Proofs.Valuation.ValuationDerivationKaehlerMem2
public import Proofs.Kaehler.KaehlerPolySubmodule2
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq11

public section

namespace AuxNs3019.AuxNs4487

open AuxNs3019.AuxNs1254 AuxNs3019.AuxNs6255 AuxNs3019.aux_sym_2892 aux_sym_5167.V.aux_sym_7037

theorem aux_lem_18415 : auxDef_4005 :=
  aux_lem_12937 aux_lem_18780 aux_lem_17803

theorem aux_lem_27753 (G : ℕ → ℕ) (h : numberFieldPolyFinrankDef_11 G) : polyDef_60 (G 7) :=
  aux_lem_5989 aux_lem_2070
    (aux_lem_21092 AuxNs6018.aux_lem_5960 aux_lem_28029 aux_lem_14308
      aux_lem_8549) G h

theorem AuxNs6350.aux_lem_30662 {N B : ℕ} (h : AuxNs6350 N)
    (hB : polyDef_60 B) : euclideanDef_8 (N + (B + 8) + 4) :=
  aux_lem_27790 N (B + 8) h (aux_lem_11338 (B + 1)
    (aux_lem_4648 B (aux_lem_15658 B hB)))

theorem aux_exists_lem_515 (hP : numberFieldMvpolyFinrankDef_82 auxDef_11253) (hH : numberFieldPolyFinrankDef_16)
    (hU : auxDef_4572) : ∃ N, euclideanDef_8 N := by
  obtain ⟨N, hN⟩ := (aux_lem_26637 hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, AuxNs6350.aux_lem_30662 (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem aux_lem_28524 {G : ℕ → ℕ} (hG : Monotone G) (hF : auxDef_8823 G)
    (hD : numberFieldFinrankDef_15 G) (hP : numberFieldPolyFinrankDef_11 G) :
    AuxNs6350 (auxDef_4904 G) ∧ AuxNs3486 (auxDef_4904 G + 7) :=
  aux_lem_10533.aux_lem_28524 aux_lem_18415 aux_lem_27753 hG hF hD hP

theorem aux_lem_482 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : auxDef_8823 G)
    (hD : numberFieldFinrankDef_15 G) (hP : numberFieldPolyFinrankDef_11 G) :
    AuxNs2440.AuxNs6350 (G' 0) ∧ AuxNs2440.AuxNs3486 (G' 0) :=
  aux_lem_10533.aux_lem_482 aux_lem_18415 aux_lem_27753 hL hF hD hP

theorem aux_lem_31807 : AuxNs2440.auxDef_8742 :=
  aux_lem_10533.aux_lem_22870 aux_lem_18415 aux_lem_27753

theorem aux_lem_30662 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : auxDef_8823 G)
    (hD : numberFieldFinrankDef_15 G) (hP : numberFieldPolyFinrankDef_11 G) : euclideanDef_8 (G' 0) := by
  have key := (aux_lem_28524 hL.1.1 hF hD hP).1.aux_lem_30662 (aux_lem_27753 G hP)
  have h₁ := aux_le_lem_5096 hL.1
  have h₂ := (hL.1.up (hL.1.aux_sym_266 h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ auxDef_4904 G := by
    rw [auxDef_4904, auxDef_13558]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end AuxNs3019.AuxNs4487
