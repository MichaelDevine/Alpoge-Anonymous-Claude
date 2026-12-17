module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open aux_sym_4157

namespace AuxNs2009

private theorem aux_ne_zero_lem_677 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem aux_ne_zero_lem_1067 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private theorem complex_lem_217 (Λ : PeriodPair) (p : ℕ) [NeZero p] (a ζ : ℂ) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, a] : Fin 2 → ℂ) =
      complexDef_570 Λ p (p * ζ / Λ.ω₁) (p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁) := by
  have h₁ := aux_ne_zero_lem_677 Λ
  have h₂ := aux_ne_zero_lem_1067 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  funext i
  fin_cases i <;> simp [complexDef_570] <;> field_simp

private theorem complex_norm_le_lem_146 (Λ : PeriodPair) (p a : ℕ) (r : ℝ) (ζ : ℂ) (h_step_23599 : AuxStruct253 Λ)
    (h : p * (a + 1) * ‖ζ‖ ≤ r * ‖Λ.ω₁‖) :
    ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
      ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
  have h₁ : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_677 Λ)
  have h₂ : ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ := h_step_23599.1
  have hz := norm_nonneg ζ
  have hA : ‖(p : ℂ) * ζ / Λ.ω₁‖ = p * ‖ζ‖ / ‖Λ.ω₁‖ := by simp
  have hB : ‖(p : ℂ) * a * ζ / Λ.ω₂‖ = p * a * ‖ζ‖ / ‖Λ.ω₂‖ := by simp
  have hB' : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₂‖ ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ :=
    div_le_div_of_nonneg_left (by positivity) h₁ h₂
  have hsum : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₁‖ + p * ‖ζ‖ / ‖Λ.ω₁‖ ≤ r := by
    rw [← add_div, div_le_iff₀ h₁]; nlinarith
  have hpa : (0 : ℝ) ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  have hp1 : (0 : ℝ) ≤ p * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  refine ⟨by rw [hA]; linarith, by rw [hB]; linarith, ?_⟩
  calc _ ≤ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ + ‖(p : ℂ) * ζ / Λ.ω₁‖ := norm_sub_le _ _
    _ ≤ r := by rw [hA, hB]; linarith

end AuxNs2009

open AuxNs2009 in
theorem aux_lem_28710 : AuxNs2009 := by
  intro hAn h_step_10895 h_step_43722 p _ Λ c S S' Φ a k n r R E σ hp h_step_23599 hn hR hσ hrn h_step_45546 h_step_40546 hS hΦ aux_sym_8526
  set F : ℂ → ℂ := fun ζ => matrixComplexSumDef_6 Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)])
    with hF
  have h_step_41736 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
        ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine complex_norm_le_lem_146 Λ p a r ζ h_step_23599 (le_trans ?_ h_step_40546)
    gcongr
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    intro ζ hζ
    obtain ⟨ht, hu, -⟩ := h_step_41736 ζ hζ
    have h_step_52772 : ∀ (i : Fin 2) (b : Fin 2 → ZMod p),
        (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ) i + aux_sym_728 Λ b ∉
          Λ.lattice := by
      intro i b
      rw [complex_lem_217 Λ p]
      fin_cases i
      · simpa [complexDef_570] using h_step_10895 p Λ 0 _ b hp h_step_23599 (ht.trans h_step_45546)
      · simpa [complexDef_570] using h_step_10895 p Λ 1 _ b hp h_step_23599 (hu.trans h_step_45546)
    have hg : DifferentiableAt ℂ
        (fun ζ : ℂ => (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ)) ζ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact ((hAn p Λ c _ h_step_52772).differentiableAt.comp ζ hg).differentiableWithinAt
  have hbound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖F ζ‖ ≤ E / σ ^ 2 := by
    intro ζ hζ
    obtain ⟨ht, hu, hs⟩ := h_step_41736 ζ hζ
    set t : ℂ := p * ζ / Λ.ω₁
    set s : ℂ := p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁
    have aux_sym_1270 : t + s = p * a * ζ / Λ.ω₂ := by ring
    have aux_sym_6778 : ‖t‖ ≤ r := ht
    have h_step_7907 : ‖t + s‖ ≤ r := by rw [aux_sym_1270]; exact hu
    have aux_sym_6739 : |t.im| ≤ 1 / n := (Complex.abs_im_le_norm t).trans (aux_sym_6778.trans hrn)
    have aux_sym_1515 : Φ t s = S t * S' (t + s) * F ζ := by
      rw [aux_sym_8526 t s (aux_sym_6778.trans h_step_45546) (h_step_7907.trans h_step_45546), hF]
      simp only
      rw [complex_lem_217 Λ p]
    have hE := hΦ t s aux_sym_6739 hs
    obtain ⟨hS₁, -⟩ := hS t aux_sym_6778
    obtain ⟨-, hS₂⟩ := hS (t + s) h_step_7907
    rw [aux_sym_1515, norm_mul, norm_mul] at hE
    rw [le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (F ζ)
    calc ‖F ζ‖ * σ ^ 2 = σ * σ * ‖F ζ‖ := by ring
      _ ≤ ‖S t‖ * ‖S' (t + s)‖ * ‖F ζ‖ := by gcongr
      _ ≤ E := hE
  have hC := h_step_43722 F R (E / σ ^ 2) k hR hdiff hbound
  show ‖iteratedDeriv k F 0‖ ≤ _
  calc _ ≤ _ := hC
    _ = k.factorial * E / (σ ^ 2 * R ^ k) := by ring

end AuxNs3019.AuxNs6114.AuxNs4897
