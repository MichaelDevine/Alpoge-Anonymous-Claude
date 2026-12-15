module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart30

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open scoped NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1218

open AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open scoped Classical in
theorem artin_galois_eq_of_inj_lem_38 {κ ν : Type} (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ) (x y : ν)
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0) :
    CombinatoricsGraphNs232.artinGaloisDef_306 (Function.update pos α₀ y) σ IsComplexAnalyticMemPred2 = CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2 ∘ Equiv.swap (x, σ) (y, σ) := by
  classical
  have hyx : y ≠ x := fun h => hy ⟨α₀, hx.trans h.symm⟩
  have h_det_eq_hyp_6 : ∀ β, Function.update pos α₀ y β = if β = α₀ then y else pos β := fun β => by
    rw [Function.update_apply]
  have hinj : Function.Injective (Function.update pos α₀ y) := by
    intro a b hab
    rw [h_det_eq_hyp_6, h_det_eq_hyp_6] at hab
    by_cases ha : a = α₀ <;> by_cases hb : b = α₀
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd ⟨b, hab.symm⟩ hy
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd ⟨a, hab⟩ hy
    · rw [if_neg ha, if_neg hb] at hab
      exact hpos hab
  funext ⟨γ, τ'⟩
  rw [Function.comp_apply]
  by_cases hτ : τ' = σ
  · rw [hτ]
    by_cases hγx : γ = x
    · rw [hγx, Equiv.swap_apply_left]
      simp only [CombinatoricsGraphNs232.artinGaloisDef_306, if_true]
      rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
      · rfl
      · rintro ⟨a, ha⟩
        exact hy ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        rw [h_det_eq_hyp_6] at ha
        by_cases h : a = α₀
        · rw [if_pos h] at ha
          exact hyx ha
        · rw [if_neg h] at ha
          exact h (hpos (ha.trans hx.symm))
    by_cases h_step_hyp_37332 : γ = y
    · rw [h_step_hyp_37332, Equiv.swap_apply_right]
      simp only [CombinatoricsGraphNs232.artinGaloisDef_306, if_true]
      have h1 : Function.update pos α₀ y α₀ = y := by rw [h_det_eq_hyp_6, if_pos rfl]
      rw [← hx, hpos.extend_apply]
      have h2 := hinj.extend_apply IsComplexAnalyticMemPred2 0 α₀
      rwa [h1] at h2
    have coeff_ne_zero_of_val_lem : (γ, σ) ≠ (x, σ) := fun h => hγx (congrArg Prod.fst h)
    have hne' : (γ, σ) ≠ (y, σ) := fun h => h_step_hyp_37332 (congrArg Prod.fst h)
    rw [Equiv.swap_apply_of_ne_of_ne coeff_ne_zero_of_val_lem hne']
    simp only [CombinatoricsGraphNs232.artinGaloisDef_306, if_true]
    by_cases hr : ∃ β, pos β = γ
    · obtain ⟨β, rfl⟩ := hr
      have hβ : β ≠ α₀ := fun h => hγx (by rw [h, hx])
      have hβ' : Function.update pos α₀ y β = pos β := by rw [h_det_eq_hyp_6, if_neg hβ]
      rw [hpos.extend_apply]
      have h2 := hinj.extend_apply IsComplexAnalyticMemPred2 0 β
      rwa [hβ'] at h2
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ ?_]
      rintro ⟨a, ha⟩
      rw [h_det_eq_hyp_6] at ha
      by_cases h : a = α₀
      · rw [if_pos h] at ha
        exact h_step_hyp_37332 ha.symm
      · rw [if_neg h] at ha
        exact hr ⟨a, ha⟩
  · have coeff_ne_zero_of_val_lem : (γ, τ') ≠ (x, σ) := fun h => hτ (congrArg Prod.snd h)
    have hne' : (γ, τ') ≠ (y, σ) := fun h => hτ (congrArg Prod.snd h)
    rw [Equiv.swap_apply_of_ne_of_ne coeff_ne_zero_of_val_lem hne']
    simp only [CombinatoricsGraphNs232.artinGaloisDef_306, if_neg hτ]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1218
