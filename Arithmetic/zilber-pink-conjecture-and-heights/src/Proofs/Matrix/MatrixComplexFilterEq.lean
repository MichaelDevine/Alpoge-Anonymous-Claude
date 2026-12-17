import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem card_eq_of_complex_finset_lem_3 (M : ℕ) (T : Finset (aux_sym_6119 g M)) (τ τ' : aux_sym_3628 g) (s : ℂ)
    (h : aux_sym_9136 M τ' = s • aux_sym_9136 M τ) : aux_sym_4076 M T τ' = s ^ T.card * aux_sym_4076 M T τ := by
  unfold aux_sym_4076
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem complex_lem_143 (aux_sym_5948 : complexDef_634) (M : ℕ) (c : aux_sym_6119 g M) :
    AnalyticOnNhd ℂ (fun v : complexDef_360 g => aux_sym_9136 M (sym v) c) (aux_sym_7103 g) :=
  (aux_sym_5948 g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem complex_of_finset_lem_2 (aux_sym_5948 : complexDef_634) (M : ℕ) (T : Finset (aux_sym_6119 g M)) :
    AnalyticOnNhd ℂ (fun v : complexDef_360 g => aux_sym_4076 M T (sym v)) (aux_sym_7103 g) := fun v aux_sym_6589 => by
  unfold aux_sym_4076
  exact Finset.analyticAt_fun_prod T fun c _ => complex_lem_143 aux_sym_5948 M c v aux_sym_6589

private theorem continuous_lem_12 (aux_sym_5948 : complexDef_634) (M : ℕ) :
    ContinuousOn (fun v : complexDef_360 g => aux_sym_9136 M (sym v)) (aux_sym_7103 g) :=
  continuousOn_pi.2 fun c => (complex_lem_143 aux_sym_5948 M c).continuousOn

private theorem continuous_lem_117 : Continuous (aux_sym_1184 (g := g)) := by
  unfold aux_sym_1184
  fun_prop

theorem aux_lem_7276 : aux_decl_723 := by
  intro a2 loc aux_sym_4350 aux_sym_4079 aux_sym_725 aux_sym_5948 aux_sym_9946 g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨aux_sym_472 g M, aux_sym_1797 M c₀ T, complexFinsetOptionDef M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (complex_lem_143 aux_sym_5948 M c₀).continuousOn
    have h2 := (complex_of_finset_lem_2 aux_sym_5948 M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (aux_sym_725 g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [aux_sym_1797, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v aux_sym_6589
    exact ((aux_sym_4350 g).2.2.2 γ v aux_sym_6589.1).1
  · intro γ hγ v aux_sym_6589
    obtain ⟨h_step_738, h0, hχ⟩ := aux_sym_6589
    have hd := (aux_sym_4350 g).2.2.2 γ v h_step_738
    have hsym : sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) := ((aux_sym_4079 g v).2 γ hd.1).2.1
    obtain ⟨s, hs, aux_sym_4750⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) h_step_738
    have hn : aux_sym_9136 M (sym (auxDef_2809 γ v)) = s • aux_sym_9136 M (sym v) := by rw [hsym, aux_sym_4750]
    have hχ' := card_eq_of_complex_finset_lem_3 M T _ _ s hn
    have hc0 : aux_sym_9136 M (sym (auxDef_2809 γ v)) c₀ = s * aux_sym_9136 M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [complexFinsetOptionDef, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [complexFinsetOptionDef, Option.elim, aux_sym_177, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v aux_sym_6589
    obtain ⟨h_step_738, h0, hχ⟩ := aux_sym_6589
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((complex_lem_143 aux_sym_5948 M c₀ v h_step_738).pow _).div (complex_of_finset_lem_2 aux_sym_5948 M T v h_step_738) hχ
    | some c =>
      exact (complex_lem_143 aux_sym_5948 M c v h_step_738).div (complex_lem_143 aux_sym_5948 M c₀ v h_step_738) h0
  · intro v aux_sym_6589
    obtain ⟨f, hf⟩ := aux_sym_9946 g M 𝒯 hL c₀ v aux_sym_6589.1 aux_sym_6589.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, h_step_9580, h_step_3164, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (aux_sym_1184 '' K₀) := h_step_3164.image continuous_lem_117
    have h_step_7039 : aux_sym_1184 '' K₀ ⊆ aux_sym_7103 g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (aux_sym_1184 τ) ∈ aux_sym_5808 g
      rw [(aux_sym_4350 g).1 τ (h_step_9580 hτ)]
      exact h_step_9580 hτ
    let F : complexDef_360 g → ℝ := fun w => (R * ‖aux_sym_9136 M (sym w) c₀‖ - ‖aux_sym_9136 M (sym w)‖) ⊓
      (R * ‖aux_sym_4076 M T (sym w)‖ - ‖aux_sym_9136 M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (aux_sym_7103 g) := by
      have h1 := (complex_lem_143 aux_sym_5948 M c₀).continuousOn
      have h2 := (complex_of_finset_lem_2 aux_sym_5948 M T).continuousOn
      have h3 := continuous_lem_12 aux_sym_5948 M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨aux_sym_1184 '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, h_step_9403⟩
      have hwH := h_step_7039 hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at h_step_9403
      obtain ⟨hθ, hχ⟩ := h_step_9403
      have aux_sym_8036 : aux_sym_9136 M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : aux_sym_9136 M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact aux_sym_8036 (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖aux_sym_9136 M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono h_step_7039) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v aux_sym_6589 hxK
      obtain ⟨h_step_738, h0, hχ⟩ := aux_sym_6589
      have hb : ∀ j, ‖complexFinsetOptionDef M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖aux_sym_9136 M (sym v)‖ ≤ R * ‖aux_sym_9136 M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [complexFinsetOptionDef, Option.elim, aux_sym_177, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have h_step_41878 : ‖aux_sym_9136 M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖aux_sym_4076 M T (sym v)‖ := by
        have := hb none
        simp only [complexFinsetOptionDef, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖aux_sym_9136 M (sym v)‖ ^ 4 ^ g ≤ ‖aux_sym_4076 M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖aux_sym_9136 M (sym v)‖ ^ 4 ^ g ≤ (R * ‖aux_sym_9136 M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖aux_sym_9136 M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖aux_sym_4076 M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left h_step_41878 (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖aux_sym_4076 M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', h_step_11797, hτ⟩ := hK₀ T hT (sym v) h_step_738 hε
      have h_step_33988 := h_step_9580 h_step_11797
      have hw : sym (aux_sym_1184 τ') = τ' := (aux_sym_4350 g).1 τ' h_step_33988
      have hwH : aux_sym_1184 τ' ∈ aux_sym_7103 g := by
        show sym (aux_sym_1184 τ') ∈ aux_sym_5808 g
        rw [hw]
        exact h_step_33988
      have hact : auxDef_2809 γ (aux_sym_1184 τ') = v := by
        unfold auxDef_2809
        rw [hw, ← hτ]
        exact ((aux_sym_4350 g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : auxDef_2809 γ⁻¹ v = aux_sym_1184 τ' := by
        rw [← hact, ← ((aux_sym_4350 g).2.2.2 γ (aux_sym_1184 τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (aux_sym_4350 g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, aux_sym_4750⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' h_step_33988
      rw [← hτ] at aux_sym_4750
      have hχs := card_eq_of_complex_finset_lem_3 M T _ _ s aux_sym_4750
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', h_step_11797, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [aux_sym_4750, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [aux_sym_4750, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at h_step_41878
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖aux_sym_9136 M τ'‖ ≤ R * (‖s‖ * ‖aux_sym_9136 M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖aux_sym_9136 M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖aux_sym_9136 M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖aux_sym_4076 M T τ'‖) := h_step_41878
          _ = ‖s‖ ^ 4 ^ g * (R * ‖aux_sym_4076 M T τ'‖) := by ring

end aux_sym_9078.aux_sym_5475
