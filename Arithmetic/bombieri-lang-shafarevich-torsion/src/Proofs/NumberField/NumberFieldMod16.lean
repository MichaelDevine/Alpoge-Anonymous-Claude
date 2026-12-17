import Proofs.NumberField.NumberFieldPlaceMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.One (matrixDef_112)

theorem aux_lem_10971 (hz : numberFieldMatrixDef_2) (hh : AuxNs6795)
    (hb : AuxNs1026) (hfc : AuxNs4746) (hn : auxDef_4995) (hfi : AuxNs6493)
    (hu : auxDef_11224) (he : AuxNs4299) (hrel : AuxNs2585) (hinf : placeDef_32)
    (hfin : AuxNs1958) (aux_sym_10391 : AuxNs3639) (hg : finrankDef_4) (hm : logSumDef_21)
    (hx : AuxNs2850) (aux_sym_9899 : finrankDef_67) (h_step_34659 : numberFieldPlaceFinrankDef_2) : auxDef_1146 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u aux_sym_6518 κ₁ S ν L hk hs hK h_step_24382
    h_step_33947 hKW hθ hT h_step_53399 hL h_step_31185 aux_sym_5952 hxJ aux_sym_4750 h_step_3948 h_step_25894 aux_sym_2099 h_step_48636
  obtain ⟨h_step_5822, hsg, h_step_35628⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_step_33947 hKW hT h_step_53399 aux_sym_5952
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg h_step_35628 (Nat.cast_nonneg _)) h_step_31185.ne_zero h_step_31185.dual)
      aux_sym_4750
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_step_5822 hsg h_step_31185 h_step_3948 aux_sym_5952 aux_sym_4750
  let d : aux_sym_3910 F s r := ⟨K, D, W, T, y, aux_sym_217 0 2 g, J, x, ν, L, u, aux_sym_6518, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_step_31185.ne_zero h_step_31185.dual aux_sym_2099.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_step_3829, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have h_step_26446 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : AuxNs38 (Fin s ⊕ Fin r)).auxDef_3529 W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have aux_sym_8036 : Nonempty φ := ⟨(hsurj _ h_step_26446 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : AuxNs38 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.auxDef_3529 W then (hsurj κ' h τ').choose else Classical.choice aux_sym_8036
  let ch : AuxStruct183 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : placeMatrixFinsetDef d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_step_24382, h_step_33947, hKW, hθ, hT, h_step_53399, hL, h_step_31185, aux_sym_5952, hxJ, aux_sym_4750, h_step_3948, h_step_25894, aux_sym_2099, h_step_48636,
      rfl⟩
  have hc : detDef_10 d g ch := by
    refine ⟨h_step_3829, fun κ' h τ' => ?_, hπ, hl₁⟩
    have h_step_22216 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.auxDef_3529 W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [h_step_22216]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.aux_sym_8509 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.aux_sym_77 ch e, d.placeDef_23 ch, d.placeDef_4 ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact aux_sym_9899 h_step_34659 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact aux_sym_10391 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end aux_sym_5167.AuxNs1036
