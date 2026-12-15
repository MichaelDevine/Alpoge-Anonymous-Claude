import Proofs.WittSubspace.AllDegreesFormExpStruct34

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem matrix_linear_le_lem_2016 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem matrix_linear_le_lem_2126 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← matrix_linear_le_lem_2016 z]
  exact house_add_le x (-z)

private theorem matrix_linear_eq_lem_6126 : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem matrix_linear_prop_lem_2092 {x z : F} (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x)
    (hz : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) z) : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem matrix_linear_prop_lem_1506 {x z : F} (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x)
    (hz : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) z) : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem matrix_linear_prop_lem_2564 {x : F} (hx : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def idealDef_236 (y : F) : Ideal (𝓞 F) where
  carrier := {t | IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact matrix_linear_prop_lem_2092 ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact matrix_linear_eq_lem_6126
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact matrix_linear_prop_lem_2564 ht c

theorem matrix_linear_exists_lem_302 : IsWittSubspaceEqPred1304 := by
  intro polynomial_rings_le_of_mvpoly_poly_lem_152 F _ _ g R ε hR hε h_le_hyp_6302
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ h_eq_hyp_66, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) h_eq_hyp_66 ∧ house ((s₀ : F) * g - h_eq_hyp_66) ≤ ε
  · obtain ⟨s₀, hs₀, h_step_hyp_4958, h_eq_hyp_66, val_fld_4128, h_step_hyp_51426⟩ := hex
    have h_ne_zero_hyp_1890 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨h_eq_hyp_66 / s₀, idealDef_236 (h_eq_hyp_66 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ idealDef_236 (h_eq_hyp_66 / (s₀ : F)) := by
        change IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (h_eq_hyp_66 / s₀))
        rwa [mul_div_cancel₀ _ h_ne_zero_hyp_1890]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s h_lt_hyp_96 ⟨η, hη, h_sum_le_hyp_80⟩
      have h_eq_hyp_322 : (s : F) * h_eq_hyp_66 = (s₀ : F) * η := by
        by_contra coeff_ne_zero_of_val_lem
        have hd : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * h_eq_hyp_66 - (s₀ : F) * η) :=
          matrix_linear_prop_lem_1506 (matrix_linear_prop_lem_2564 val_fld_4128 s) (matrix_linear_prop_lem_2564 hη s₀)
        have hrw : (s : F) * h_eq_hyp_66 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - h_eq_hyp_66) := by ring
        have h_step_hyp_47216 : house ((s : F) * h_eq_hyp_66 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - h_eq_hyp_66)) := matrix_linear_le_lem_2126 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - h_eq_hyp_66) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul h_step_hyp_4958 h_sum_le_hyp_80 (house_nonneg _) hR)
                  (mul_le_mul h_lt_hyp_96 h_step_hyp_51426 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have h_eq_hyp_6070 := polynomial_rings_le_of_mvpoly_poly_lem_152 F _ hd (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (h_eq_hyp_66 / s₀) = η := by
        rw [mul_div_assoc', h_eq_hyp_322, mul_div_cancel_left₀ _ h_ne_zero_hyp_1890]
      refine ⟨?_, ?_⟩
      · change IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * (h_eq_hyp_66 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact h_sum_le_hyp_80
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact matrix_linear_eq_lem_6126
    · rintro s h_lt_hyp_96 ⟨η, hη, h_sum_le_hyp_80⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, h_lt_hyp_96, η, hη, h_sum_le_hyp_80⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end Arithmetic2.AllDegreesForm
