import Proofs.CoreArithmetic.XNcardAbsExists
set_option autoImplicit false

namespace CoreArithmeticNs1418.X
open MatrixLinearNs2372
variable {g : ℕ} {𝓕 : Set (ArtinGaloisNs1088 g → ℂ)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}

theorem core_arithmetic_eq_lem_16036 (h : WellDefined 𝓕 Γ) (W : Set (ArtinGaloisNs1088 g)) : BddAbove (chains_2 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem core_arithmetic_le_lem_3934 (h : WellDefined 𝓕 Γ) (W W' : Set (ArtinGaloisNs1088 g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (core_arithmetic_eq_lem_16036 h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem core_arithmetic_lt_lem_440 (h : WellDefined 𝓕 Γ) (W W' : Set (ArtinGaloisNs1088 g)) (hW : Subvariety 𝓕 W) (hW' : Subvariety 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ chains_2 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (core_arithmetic_eq_lem_16036 h W)
  refine le_csSup (core_arithmetic_eq_lem_16036 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem core_arithmetic_le_lem_1084 {W T : Set (ArtinGaloisNs1088 g)} (hT : WittSubspaceNs904 Γ T) (h_norm_le_hyp_174 : W ⊆ T) :
    defect 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold defect
  have h : sInf {n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_norm_le_hyp_174, rfl⟩
  omega

theorem core_arithmetic_exists_of_abs_lem_4
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (h_eq_hyp_4524 : ∀ W, Subvariety 𝓕 W → ∃ S, IsLeast {S | WittSubspaceNs904 Γ S ∧ W ⊆ S} S) {W : Set (ArtinGaloisNs1088 g)}
    (hW : Subvariety 𝓕 W) :
    ∃ T, WittSubspaceNs904 Γ T ∧ W ⊆ T ∧ (∀ T', WittSubspaceNs904 Γ T' → W ⊆ T' → T ⊆ T') ∧
      defect 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, h_norm_le_hyp_174⟩, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := h_eq_hyp_4524 W hW
  refine ⟨T, hT, h_norm_le_hyp_174, fun T' h₁ h₂ => polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨h₁, h₂⟩, ?_⟩
  unfold defect
  have coeff_ne_zero_of_val_lem : ({n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_norm_le_hyp_174, rfl⟩
  obtain ⟨S, hS, h_step_hyp_20798, hSn⟩ := Nat.sInf_mem coeff_ne_zero_of_val_lem
  have h₁ : sInf {n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_norm_le_hyp_174, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨hS, h_step_hyp_20798⟩)
  have h₃ : sInf {n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem SchemesCurvesNs32 (h : WellDefined 𝓕 Γ) {S V : Set (ArtinGaloisNs1088 g)} (hS : WittSubspaceNs904 Γ S) (h_le_hyp_5670 : V ⊆ S) :
    ∀ W, Atypical 𝓕 Γ S V W → ∃ Q, (Optimal 𝓕 Γ V Q ∧ Atypical 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := core_arithmetic_le_lem_3934 h
  have hlt := core_arithmetic_lt_lem_440 h
  rintro W ⟨T, hT, -, h_step_hyp_60746, hdim⟩
  have hW : Subvariety 𝓕 W := h_step_hyp_60746.prop.1
  have hWV : W ⊆ V := fun x hx => (h_step_hyp_60746.prop.2 hx).1
  have h_norm_le_hyp_174 : W ⊆ T := fun x hx => (h_step_hyp_60746.prop.2 hx).2
  have h_lt_hyp_1472 : defect 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := core_arithmetic_le_lem_1084 (𝓕 := 𝓕) hT h_norm_le_hyp_174
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    defect 𝓕 Γ W' ≤ defect 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have h_finrank_ne_zero_hyp_2 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_step_hyp_17098 : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, h_step_hyp_19998, -, rfl⟩
    exact hmono _ _ h_step_hyp_19998⟩
  obtain ⟨U, hU, hWU, hUV, h_step_hyp_58548, hdU⟩ := Nat.sSup_mem h_finrank_ne_zero_hyp_2 h_step_hyp_17098
  have h_step_hyp_51478 : Optimal 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_step_hyp_7064 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_step_hyp_7064, hcon.trans h_step_hyp_58548, rfl⟩
    have h₁ := le_csSup h_step_hyp_17098 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_eq_hyp_4524, h_step_hyp_61450⟩ := core_arithmetic_exists_of_abs_lem_4 hmono h.2.2.2 hU
  refine ⟨U, ⟨h_step_hyp_51478, T', hT', h_eq_hyp_4524 S hS (hUV.trans h_le_hyp_5670),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_step_hyp_46972⟩ hUY
    by_contra h_eq_hyp_98
    have hss : U ⊂ Y := ⟨hUY, h_eq_hyp_98⟩
    have h₁ := h_step_hyp_51478.2.2 Y hY hss (h_step_hyp_46972.trans Set.inter_subset_left)
    have h₂ := core_arithmetic_le_lem_1084 (𝓕 := 𝓕) hT'
      (h_step_hyp_46972.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem core_arithmetic_prop_lem_636 {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) → WellDefined (forms Γ) Γ) (h : ConvexMeasureNs48 g M C κ) :
    IsCoreArithmeticLtPred48 g M C κ := fun Γ hΓ S V hS hV h_le_hyp_5670 δ D e K he hK hc => by
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | Optimal (forms Γ) Γ V Q ∧ Atypical (forms Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, linear_recurrence_eq_lem_228 Q a.1⟩,
    SchemesCurvesNs32 (hs Γ hΓ) hS h_le_hyp_5670⟩

theorem core_arithmetic_eq_lem_16530 (IsConvexMeasureExistsPred82 : ZilberPink) (h : PolynomialRingsNs966) : IsCoreArithmeticLtPred14 := fun g M h0 h1 =>
  core_arithmetic_prop_lem_636 (fun Γ hΓ => (IsConvexMeasureExistsPred82 g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end CoreArithmeticNs1418.X
