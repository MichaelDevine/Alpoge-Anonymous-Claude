module
public import Proofs.Finset.FinsetSum30
public import Proofs.Finset.ExpLogFinsetDefs
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Measure.MeasureExpLogLe25
public import Proofs.Measure.MeasurableMeasureIntegrableLe88
public import Proofs.Measure.MeasurableMeasureIntegralLe57

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833

open AuxNs5281 in
theorem of_exp_lem_2 {e : ℝ → ℝ} (he : AuxNs1583 (1 / 20) e) (g : aux_sym_6503) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (aux_sym_1391 : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let h_step_38449 : ℝ → ℝ := logDef_107 e (1 / 20) h₀ β' 0 j₂
    let h_step_44771 : ℝ → ℝ := logDef_107 e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA aux_sym_6470 : ℕ → ℕ),
      (∀ α < A, iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (aux_sym_6470 α * g.η) ∧ g.β * Real.exp (aux_sym_6470 α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (aux_decl_55 A α (h_step_44771 μ) - g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), h_step_44771 μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (aux_sym_6470 α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (aux_decl_55 A (A - 1 - α) (h_step_38449 μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → h_step_38449 μ = 0 := by
  intro h₀ β' j₂ j₃ h_step_38449 h_step_44771
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have h_step_31637 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_step_31637
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have h_step_32046 : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have aux_sym_7333 : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have h_step_17464 := g.fld_2271
  have h_step_27380 := g.fld_2681
  have h_step_448 := g.fld_1681
  have h_step_30179 : Real.exp g.η ≤ 10 / 9 := exp_le_lem_119 (by linarith)
  have hρ := aux_le_lem_3518 hh
  have h_step_22640 : (0 : ℝ) ≤ (auxDef_1837 (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have h_step_30511 : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos aux_sym_7333 hβ')]; field_simp
  have h_step_5195 : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have h_step_55358 : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have h_step_51793 : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at h_step_55358 h_step_51793
  have h_step_53199 : 15 / 16 ≤ Real.log (M / β') := by
    have h_step_17156 : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_17156
    linarith
  have h_step_20551 : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have h_step_21241 : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ aux_sym_7333]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_21241
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have aux_sym_3898 : j₂ + (auxDef_1837 (1 / 20) h₀ : ℤ) < j₃ - auxDef_1837 (1 / 20) h₀ := by
    have : ((j₂ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have h_step_45963 : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have h_step_44026 : ∀ s : ℤ, j₂ - (auxDef_1837 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + auxDef_1837 (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have h_step_48525 : (j₂ : ℝ) - (auxDef_1837 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (auxDef_1837 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_step_48525 hh.le
    have aux_sym_1112 := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at aux_sym_1112
    exact exp_le_lem_169 hβ' h_step_30511 (by linarith) (by linarith)
  have h_step_42038 : ∀ s : ℤ, j₃ - (auxDef_1837 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + auxDef_1837 (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have h_step_48525 : (j₃ : ℝ) - (auxDef_1837 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (auxDef_1837 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_step_48525 hh.le
    have aux_sym_1112 := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at aux_sym_1112
    exact exp_le_lem_169 hβ' h_step_5195 (by linarith) (by linarith)
  have h_step_52101 : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (auxDef_1837 (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + auxDef_1837 (1 / 20) h₀ ∧ j₃ - (auxDef_1837 (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + auxDef_1837 (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_step_44771 μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := exp_iff_lem_13 he hh hh' hβ' aux_sym_3898 hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact h_step_44026 _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [aux_sym_6589]; exact h_step_42038 _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_step_44771 μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, aux_sym_6589]; exact (hpq α hα).2.2.2.2 μ hμ
  have h_step_20349 : ∀ α < A, β' * Real.exp (((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [aux_sym_6589]; exact h_step_52101 _ _ (hpq α hα).2.2.1
  have h_step_29485 : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have h_step_4220 : ∀ α < A, 0 < u α := fun α hα => by linarith [h_step_29485 α hα]
  have h_step_33717 : ∀ α < A, 0 < v α := fun α hα => by linarith [h_step_29485 α hα, huv α hα]
  obtain ⟨iA, h_step_2835⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨aux_sym_6470, htA⟩ : ∃ aux_sym_6470 : ℕ → ℕ, ∀ α, aux_sym_6470 α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [h_step_2835]; exact exp_log_le_lem_89 h_step_17464 (h_step_29485 α hα) h_step_27380
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (aux_sym_6470 α * g.η) ∧
      g.β * Real.exp (aux_sym_6470 α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact exp_log_le_lem_89 h_step_17464 (le_trans (h_step_29485 α hα) (huv α hα)) h_step_27380
  have aux_sym_6565 : ∀ α < A, iA α ≤ aux_sym_6470 α := fun α hα => by
    rw [h_step_2835, htA]; exact log_le_lem_849 h_step_17464 (h_step_4220 α hα) (huv α hα) h_step_27380
  have aux_sym_9582 : ∀ α < A, aux_sym_6470 α ≤ g.K := fun α hα => by
    rw [htA]; exact log_le_of_exp_lem_7 h_step_17464 (h_step_33717 α hα) h_step_27380 (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, h_step_44771 μ ∈ Set.Icc 0 1 := aux_mem_lem_1602 he hh hh' j₂ j₃
  have h_step_11660 : ∀ μ, 0 < μ → 0 < h_step_44771 μ → h_step_44771 μ < 1 →
      (β' * Real.exp (((j₂ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases aux_sym_275 he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have h_step_41766 := h_step_52101 (j₂ - auxDef_1837 (1 / 20) h₀) (j₂ + auxDef_1837 (1 / 20) h₀) (by omega)
  have h_step_28222 := h_step_52101 (j₃ - auxDef_1837 (1 / 20) h₀) (j₃ + auxDef_1837 (1 / 20) h₀) (by omega)
  have h_step_46554 : ∀ s : ℤ, Real.log (β' * Real.exp (((s + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [exp_log_eq_lem_6 hβ', exp_log_eq_lem_6 hβ']
    push_cast
    linarith
  have h_step_15350 : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, aux_sym_6470, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have h_step_2146 : (0.8 : ℝ) = 4 / 5 := by norm_num
    have h_step_28134 : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [h_step_2146, h_step_28134]
    have h_step_14710 := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have h_step_40549 : 0 ≤ M * Real.exp g.η := by positivity
    have h_step_47333 : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨aux_sym_6565 α hα, aux_sym_9582 α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (integral_log_le_of_measurable_lem_2 g (φ := h_step_44771) (measurable_lem_115 _ _ _ _ _ _) hx h_step_11660 hP₁ hP₂
      h_step_41766 h_step_28222 u v iA aux_sym_6470 hI h_step_4220 h_step_33717 hU hV aux_sym_6565) ?_
    linarith [h_step_46554 j₂, h_step_46554 j₃]
  · refine integral_exp_le_lem_11 g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v aux_sym_6470 hI
      (fun α hα => (hV α hα).1)
    · show logDef_107 e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [logDef_107, if_neg (not_lt.2 hμ)]
    · have h1 := exp_lt_lem_20 he hh hβ' j₂ j₃ hμ h0
      have h2 := (h_step_42038 (j₃ + auxDef_1837 (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (integral_exp_le_of_measurable_lem_2 g (φ := h_step_44771) (ψ := h_step_38449) (measurable_lem_115 _ _ _ _ _ _) hx
      h_step_11660 hP₁ hP₂ h_step_41766 h_step_28222 u v iA hI h_step_4220 hU aux_sym_1391 ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨aux_sym_2346 he hh hh' hβ' h_step_45963 hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (h_step_20349 α hα)⟩
        have e1 : Real.exp (((auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          exp_le_lem_119 (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨eq_zero_of_exp_lem_3 he hh hβ' j₂ hμ0 (le_trans (h_step_52101 _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 h_step_30179 (Real.exp_pos _).le (by positivity)
        have h3 := (h_step_42038 (j₃ - auxDef_1837 (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [h_step_46554 j₂, h_step_46554 j₃]
  · intro μ hμ
    refine eq_zero_of_exp_lem_6 he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(auxDef_1837 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      exp_le_lem_222 (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end aux_sym_9833
