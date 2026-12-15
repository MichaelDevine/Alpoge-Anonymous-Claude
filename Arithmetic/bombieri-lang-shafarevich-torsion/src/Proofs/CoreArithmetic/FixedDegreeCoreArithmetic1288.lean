import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.One (MatrixStruct32)

theorem core_arithmetic_prop_lem_1288 (hz : MatrixStruct24) (hh : WittSubspaceNs1190)
    (hb : ArtinGaloisBoundsNs) (hfc : CoreArithmeticNs2782) (hn : IsWittSubspaceEqPred594) (hfi : MatrixLinearNs2766)
    (hu : IsWittSubspaceNeZeroPred40) (he : WittSubspaceNs728) (hrel : PolynomialRingsNs830) (hinf : IsInfPlaceLePred)
    (hfin : WittSubspaceNs314) (primeSpectrumIdealDef_6 : WittSubspaceNs604) (hg : IsFinrankLogSumLePred) (hm : IsLogSumLePred6)
    (hx : WittSubspaceNs464) (IsTensorLiouvillePropPred10 : IsFinrankLePred72) (h_ne_hyp_284 : InfPlaceFinPlaceFinrankStruct) : IsWittSubspaceEqPred102 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u inf_place_fld_8 κ₁ S ν L hk hs hK h_step_hyp_27566
    h_eq_hyp_5894 hKW hθ hT h_nat_deg_le_hyp_114 hL h_le_hyp_8720 matrix_eq_zero_lem_168 hxJ artin_galois_eq_lem_4258 h_eq_hyp_646 h_card_le_hyp_208 artin_galois_exists_of_submodule_matrix_lem h_eq_hyp_8506
  obtain ⟨h_lt_hyp_224, hsg, h_lt_hyp_1466⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_eq_hyp_5894 hKW hT h_nat_deg_le_hyp_114 matrix_eq_zero_lem_168
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg h_lt_hyp_1466 (Nat.cast_nonneg _)) h_le_hyp_8720.ne_zero h_le_hyp_8720.dual)
      artin_galois_eq_lem_4258
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_lt_hyp_224 hsg h_le_hyp_8720 h_eq_hyp_646 matrix_eq_zero_lem_168 artin_galois_eq_lem_4258
  let d : WittSubspaceFactorsNs F s r := ⟨K, D, W, T, y, artinGaloisDef_40 0 2 g, J, x, ν, L, u, inf_place_fld_8, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_le_hyp_8720.ne_zero h_le_hyp_8720.dual artin_galois_exists_of_submodule_matrix_lem.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_step_hyp_4362, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have h_eq_hyp_4560 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : WittSubspaceNs8 (Fin s ⊕ Fin r)).IsLinearRecurrenceEqZeroPred W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have coeff_ne_zero_of_val_lem : Nonempty φ := ⟨(hsurj _ h_eq_hyp_4560 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : WittSubspaceNs8 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.IsLinearRecurrenceEqZeroPred W then (hsurj κ' h τ').choose else Classical.choice coeff_ne_zero_of_val_lem
  let ch : WittSubspaceStruct172 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : IsFinPlaceMatrixPropPred d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_step_hyp_27566, h_eq_hyp_5894, hKW, hθ, hT, h_nat_deg_le_hyp_114, hL, h_le_hyp_8720, matrix_eq_zero_lem_168, hxJ, artin_galois_eq_lem_4258, h_eq_hyp_646, h_card_le_hyp_208, artin_galois_exists_of_submodule_matrix_lem, h_eq_hyp_8506,
      rfl⟩
  have hc : IsFinPlaceDetNeZeroPred d g ch := by
    refine ⟨h_step_hyp_4362, fun κ' h τ' => ?_, hπ, hl₁⟩
    have h_mem_hyp_1784 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.IsLinearRecurrenceEqZeroPred W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [h_mem_hyp_1784]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.sum_exists_of_abs_lem ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.mvpolyPolyCoeffDef ch e, d.finPlaceInfPlaceDef ch, d.finPlaceDef_4 ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact IsTensorLiouvillePropPred10 h_ne_hyp_284 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact primeSpectrumIdealDef_6 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end Arithmetic2.FixedDegree
