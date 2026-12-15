module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_prop_lem_3290 (h_eq_hyp_1392 : InjNatDegSumStruct)
    (h_step_hyp_390 : ArtinGaloisStruct314) (h_step_hyp_52974 : IsArtinGaloisLtPred102) (hRoot : AbsStruct114)
    (h_step_hyp_28868 : IsArtinGaloisEqPred1258) (h_step_hyp_20934 : IsArtinGaloisEqPred2154) (h_step_hyp_9110 : CoeffAbsStruct)
    (h_step_hyp_50236 : LogStruct12) (h_eq_hyp_244 : InjCoeffNatDegStruct) (h_step_hyp_53372 : IsArtinGaloisEqPred1938)
    (h_step_hyp_14198 : IsArtinGaloisEqPred1646) (h_step_hyp_6282 : IsArtinGaloisEqZeroPred8) (h_step_hyp_5104 : IsArtinGaloisEqPred586)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : IsArtinGaloisEqPred1836 A C := fun hA hC =>
  h_step_hyp_5104 A C h_step_hyp_6282 <| h_step_hyp_14198 A C (h_step_hyp_20934 h_step_hyp_390 h_step_hyp_52974 hRoot (h_step_hyp_28868 h_eq_hyp_1392)) <|
    h_step_hyp_53372 A C h_step_hyp_9110 h_step_hyp_50236 h_eq_hyp_244 hA hC

theorem core_arithmetic_prop_lem_3224 (h_eq_hyp_1392 : InjNatDegSumStruct)
    (h_step_hyp_390 : ArtinGaloisStruct314) (h_step_hyp_52974 : IsArtinGaloisLtPred102) (hRoot : AbsStruct114)
    (h_step_hyp_28868 : IsArtinGaloisEqPred1258) (h_step_hyp_20934 : IsArtinGaloisEqPred2154) (h_step_hyp_9110 : CoeffAbsStruct)
    (h_step_hyp_50236 : LogStruct12) (h_eq_hyp_244 : InjCoeffNatDegStruct) (h_step_hyp_53372 : IsArtinGaloisEqPred1938)
    (h_step_hyp_14198 : IsArtinGaloisEqPred1646) (h_step_hyp_6282 : IsArtinGaloisEqZeroPred8) (h_step_hyp_5104 : IsArtinGaloisEqPred586)
    (h_step_hyp_44092 : IsArtinGaloisEqPred436) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    IsArtinGaloisEqPred216 A C := fun hA hC =>
  h_step_hyp_44092 _ _ (core_arithmetic_prop_lem_3290 h_eq_hyp_1392 h_step_hyp_390 h_step_hyp_52974 hRoot h_step_hyp_28868 h_step_hyp_20934
    h_step_hyp_9110 h_step_hyp_50236 h_eq_hyp_244 h_step_hyp_53372 h_step_hyp_14198 h_step_hyp_6282 h_step_hyp_5104 A C hA hC)

private theorem core_arithmetic_eq_of_computable_lem_26 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem core_arithmetic_eq_of_computable_lem_32 {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem core_arithmetic_prop_lem_784 (h_eq_hyp_1392 : InjNatDegSumStruct)
    (h_step_hyp_390 : ArtinGaloisStruct314) (h_step_hyp_52974 : IsArtinGaloisLtPred102) (hRoot : AbsStruct114)
    (h_step_hyp_28868 : IsArtinGaloisEqPred1258) (h_step_hyp_20934 : IsArtinGaloisEqPred2154) (h_step_hyp_9110 : CoeffAbsStruct)
    (h_step_hyp_50236 : LogStruct12) (h_eq_hyp_244 : InjCoeffNatDegStruct) (h_step_hyp_53372 : IsArtinGaloisEqPred1938)
    (h_step_hyp_14198 : IsArtinGaloisEqPred1646) (h_step_hyp_6282 : IsArtinGaloisEqZeroPred8) (h_step_hyp_5104 : IsArtinGaloisEqPred586)
    (h_step_hyp_44092 : IsArtinGaloisEqPred436) (hComp : IsComputableEqPred102) : IsArtinGaloisEqPred1644 := by
  rintro ⟨A, h_step_hyp_34548, hA⟩ ⟨C, h_compact_hyp_6, hC⟩
  exact ⟨coreArithmeticDef_2100 (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (core_arithmetic_eq_of_computable_lem_26 h_step_hyp_34548) (core_arithmetic_eq_of_computable_lem_32 h_compact_hyp_6)).2.2,
    core_arithmetic_prop_lem_3224 h_eq_hyp_1392 h_step_hyp_390 h_step_hyp_52974 hRoot h_step_hyp_28868 h_step_hyp_20934 h_step_hyp_9110 h_step_hyp_50236 h_eq_hyp_244
      h_step_hyp_53372 h_step_hyp_14198 h_step_hyp_6282 h_step_hyp_5104 h_step_hyp_44092 _ _ hA hC⟩

theorem core_arithmetic_prop_lem_768 (h_eq_hyp_1392 : InjNatDegSumStruct)
    (h_step_hyp_390 : ArtinGaloisStruct314) (h_step_hyp_52974 : IsArtinGaloisLtPred102) (hRoot : AbsStruct114)
    (h_step_hyp_28868 : IsArtinGaloisEqPred1258) (h_step_hyp_20934 : IsArtinGaloisEqPred2154) (h_step_hyp_9110 : CoeffAbsStruct)
    (h_step_hyp_50236 : LogStruct12) (h_eq_hyp_244 : InjCoeffNatDegStruct) (h_step_hyp_53372 : IsArtinGaloisEqPred1938)
    (h_step_hyp_14198 : IsArtinGaloisEqPred1646) (h_step_hyp_6282 : IsArtinGaloisEqZeroPred8) (h_step_hyp_5104 : IsArtinGaloisEqPred586)
    (h_step_hyp_44092 : IsArtinGaloisEqPred436) (hComp : IsComputableEqPred102)
    (listHeight : IsComputableEqPred16) (h_step_hyp_26264 : IsComputableEqPred58) : IsArtinGaloisEqPred1670 :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := core_arithmetic_prop_lem_784 h_eq_hyp_1392 h_step_hyp_390 h_step_hyp_52974 hRoot h_step_hyp_28868 h_step_hyp_20934
      h_step_hyp_9110 h_step_hyp_50236 h_eq_hyp_244 h_step_hyp_53372 h_step_hyp_14198 h_step_hyp_6282 h_step_hyp_5104 h_step_hyp_44092 hComp hA hC
    exact h_step_hyp_26264 listHeight B hBc hB

theorem core_arithmetic_prop_lem_1266 (h_eq_hyp_1392 : InjNatDegSumStruct)
    (h_step_hyp_390 : ArtinGaloisStruct314) (h_step_hyp_52974 : IsArtinGaloisLtPred102) (hRoot : AbsStruct114)
    (h_step_hyp_28868 : IsArtinGaloisEqPred1258) (h_step_hyp_20934 : IsArtinGaloisEqPred2154) (h_step_hyp_9110 : CoeffAbsStruct)
    (h_step_hyp_50236 : LogStruct12) (h_eq_hyp_244 : InjCoeffNatDegStruct) (h_step_hyp_53372 : IsArtinGaloisEqPred1938)
    (h_step_hyp_14198 : IsArtinGaloisEqPred1646) (h_step_hyp_6282 : IsArtinGaloisEqZeroPred8) (h_step_hyp_5104 : IsArtinGaloisEqPred586)
    (hComp : IsComputableEqPred102) (listHeight : IsComputableEqPred16)
    (h_step_hyp_56286 : IsComputableEqPred142) : IsArtinGaloisEqPred2260 := by
  rintro ⟨A, h_step_hyp_34548, hA⟩ ⟨C, h_compact_hyp_6, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (core_arithmetic_eq_of_computable_lem_26 h_step_hyp_34548) (core_arithmetic_eq_of_computable_lem_32 h_compact_hyp_6)
  exact h_step_hyp_56286 listHeight _ _ hc.1 hc.2.1
    (core_arithmetic_prop_lem_3290 h_eq_hyp_1392 h_step_hyp_390 h_step_hyp_52974 hRoot h_step_hyp_28868 h_step_hyp_20934 h_step_hyp_9110
      h_step_hyp_50236 h_eq_hyp_244 h_step_hyp_53372 h_step_hyp_14198 h_step_hyp_6282 h_step_hyp_5104 _ _ hA hC)

end Arithmetic2.Roth.Subspace2
