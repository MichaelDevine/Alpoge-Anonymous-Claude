import Proofs.NumberField.NumberFieldPlaceFinrank24

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_lem_13341 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem aux_le_lem_9123 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← aux_eq_lem_13341 z]
  exact house_add_le x (-z)

private theorem aux_lem_14448 : traceDef_2 (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem aux_lem_27497 {x z : F} (hx : traceDef_2 (id : 𝓞 F → 𝓞 F) x)
    (hz : traceDef_2 (id : 𝓞 F → 𝓞 F) z) : traceDef_2 (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem aux_lem_20498 {x z : F} (hx : traceDef_2 (id : 𝓞 F → 𝓞 F) x)
    (hz : traceDef_2 (id : 𝓞 F → 𝓞 F) z) : traceDef_2 (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem aux_lem_33070 {x : F} (hx : traceDef_2 (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    traceDef_2 (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def idealDef_90 (y : F) : Ideal (𝓞 F) where
  carrier := {t | traceDef_2 (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact aux_lem_27497 ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact aux_lem_14448
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact aux_lem_33070 ht c

theorem aux_lem_6198 : auxDef_11605 := by
  intro aux_sym_8976 F _ _ g R ε hR hε h_step_22698
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ h_step_565, traceDef_2 (id : 𝓞 F → 𝓞 F) h_step_565 ∧ house ((s₀ : F) * g - h_step_565) ≤ ε
  · obtain ⟨s₀, hs₀, h_step_4372, h_step_565, aux_sym_6897, h_step_45553⟩ := hex
    have h_step_50409 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨h_step_565 / s₀, idealDef_90 (h_step_565 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ idealDef_90 (h_step_565 / (s₀ : F)) := by
        change traceDef_2 (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (h_step_565 / s₀))
        rwa [mul_div_cancel₀ _ h_step_50409]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s h_step_2664 ⟨η, hη, h_step_29779⟩
      have h_step_2030 : (s : F) * h_step_565 = (s₀ : F) * η := by
        by_contra aux_sym_8036
        have hd : traceDef_2 (id : 𝓞 F → 𝓞 F) ((s : F) * h_step_565 - (s₀ : F) * η) :=
          aux_lem_20498 (aux_lem_33070 aux_sym_6897 s) (aux_lem_33070 hη s₀)
        have hrw : (s : F) * h_step_565 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - h_step_565) := by ring
        have h_step_41736 : house ((s : F) * h_step_565 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - h_step_565)) := aux_le_lem_9123 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - h_step_565) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul h_step_4372 h_step_29779 (house_nonneg _) hR)
                  (mul_le_mul h_step_2664 h_step_45553 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have h_step_34892 := aux_sym_8976 F _ hd (sub_ne_zero.mpr aux_sym_8036)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (h_step_565 / s₀) = η := by
        rw [mul_div_assoc', h_step_2030, mul_div_cancel_left₀ _ h_step_50409]
      refine ⟨?_, ?_⟩
      · change traceDef_2 (id : 𝓞 F → 𝓞 F) ((s : F) * (h_step_565 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact h_step_29779
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact aux_lem_14448
    · rintro s h_step_2664 ⟨η, hη, h_step_29779⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, h_step_2664, η, hη, h_step_29779⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end aux_sym_5167.aux_sym_10058
