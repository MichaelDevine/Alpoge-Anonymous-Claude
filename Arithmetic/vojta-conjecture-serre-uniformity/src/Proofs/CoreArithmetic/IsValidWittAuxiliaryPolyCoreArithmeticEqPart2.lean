module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem core_arithmetic_eq_lem_16382 (hN : IsWittSubspaceExistsPred212 p) (hU : IsWittSubspaceLePred82 p) (hL : CoreArithmeticNs950 p) : IsWittSubspaceExistsPred136 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, coeff_ne_zero_of_val_lem, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, coeff_ne_zero_of_val_lem, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem core_arithmetic_prop_lem_3900 (hB : WittMonoCoeffStruct p) (hT : MvpolyPolyDerivStruct32) (hTop : IsWittSubspaceEqPred1476 p)
    (hC : IsMonoIffPred p K) (hH : WittSubspaceConstructionNs p K) (hE : IsWittSubspaceEqPred714 p K) (hLog : IsSuppCoeffMemPred2 p K)
    (IsConvexMeasureExistsPred82 : IsSubmoduleCoeffMemPred p K) (hN : IsWittSubspaceExistsPred212 p) (hU : IsWittSubspaceLePred82 p) (hL : CoreArithmeticNs950 p)
    (h_le_hyp_604 : IsWittSubspaceEqPred224 p) (hK : FinrankSubmoduleSumStruct4 K) (hX : IsWittCoeffEqZeroPred p K) (hA : IsWittSubspaceEqPred710 p K) :
    WittSubspaceNs392 p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog IsConvexMeasureExistsPred82 (h_le_hyp_604 (core_arithmetic_eq_lem_16382 p hN hU hL)) hK hX

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
