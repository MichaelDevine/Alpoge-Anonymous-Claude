import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

private theorem aux_le_lem_70 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (aux_sym_5952 : 0 < J)
    (h : aux_sym_2211 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 aux_sym_5952
  linarith

theorem aux_lem_30740 (hH : numberFieldPlaceDef_4) (hW : auxDef_5949) (hP : numberFieldDef_190) : AuxNs1286 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M aux_sym_5952 hz hu hM h_step_19980
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => aux_le_lem_70 aux_sym_5952 (hz l).1
  exact ⟨h_step_31128, (hW ι n s k τ u hn hnk fun l => ⟨h_step_31128 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M aux_sym_5952 hz hu hM h_step_19980⟩

theorem aux_lem_32071 (hN : numberFieldPrimeLogDef_5) (hH : numberFieldPlaceDef_4) (hO : numberFieldPrimeLogDef_3) (h_step_33882 : numberFieldPrimeLogDef_6) (hSC : numberFieldPlaceRingHomDef_5) : numberFieldPlaceRingHomDef_2 := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c aux_sym_5952 hz h_step_43223 hq aux_sym_5010 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_step_35628, -, h_step_2030, h_step_55422, hQq, h_step_37700⟩ := hN hT F k Q' q J hk aux_sym_5952 hq aux_sym_5010
  have hz' : ∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, aux_le_lem_70 h_step_35628 (hz l).1, (hz l).2⟩
  have h_step_27837 := hO F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hz'
  have h_step_11222 := h_step_33882 hH F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hQq hz' (fun j => (h_step_43223 j j.2).1)
  have h_step_30424 := hSC hH F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hQq h_step_37700 hz' (fun j => h_step_43223 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, h_step_2030⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_step_27837.1 l
  · exact h_step_27837.2
  · fin_cases a
    · exact h_step_11222 j 0 (Or.inl rfl)
    · exact h_step_11222 j 1 (Or.inr rfl)
    · exact h_step_30424 j 2 (Or.inl rfl)
    · exact h_step_30424 j 3 (Or.inr rfl)

theorem aux_lem_5095 (hS : numberFieldMvpolyDef_19) (hV : numberFieldMvpolyPrimeDef) : numberFieldMvpolyPrimeDef_2 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ aux_sym_10966 Q' J z ρ u τ q c aux_sym_5952 hQ hτ hρ hq
  obtain ⟨h_step_17180, aux_sym_7039⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk aux_sym_10966 Q' J ρ u τ aux_sym_5952 hQ hτ (fun i => (hρ i).1) i, h_step_17180 i⟩, aux_sym_7039⟩

theorem aux_lem_6875 (hM : mvpolyRingHomDef_17) (hW : numberFieldMvpolyRingHomDef_18) : numberFieldMvpolyRingHomDef_8 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [auxDef_2074]

end aux_sym_5167.aux_sym_10058.AuxNs5223
