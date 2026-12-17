import Proofs.WittVector.WittNumberFieldPlace16
import Proofs.NumberField.NumberFieldPlaceMvpolyEq34

noncomputable section
namespace aux_sym_4781.AuxNs508

open aux_sym_4249 Polynomial NumberField aux_sym_5760

theorem aux_lem_29469 : mvpolyIdealDef_8 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C r ρ hE aux_sym_4369 hτ hℬ hB F _ _ hd J c t ϑ a b hD hc h_step_15598 htJ aux_sym_4395
    h_step_31870 hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_step_4185 : (𝒜.W.map (aux_sym_416 c t)).eval ϑ = 0 := by rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (aux_sym_416 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact aux_sym_4369 F c t ϑ hc h_step_31870 hW
  have hN : 0 < 𝒜.W.natDegree := Nat.pos_of_ne_zero fun h => by
    rw [mvpolyPolyEvalDef_8, 𝒜.monic.natDegree_eq_zero.1 h, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := mvpoly_aeval_eq_lem_104 hN hE hτ F
  have hAD : aux_sym_416 c t 𝒜.D ≠ 0 := h_step_31870
  have hBD : aux_sym_416 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_step_31870 h_step_4185 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have aux_sym_6589 := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at aux_sym_6589
  rw [ht't] at aux_sym_6589
  simp only [show t' (.inr none) = ϑ from rfl] at aux_sym_6589
  obtain ⟨u, hu, -, aux_sym_6589⟩ := aux_sym_6589
  have hη : (𝒜.W.map (aux_sym_416 c t)).eval ϑ * u = 0 := by rw [h_step_4185, zero_mul]
  have h_step_9423 : ∀ f, mvpolyPolyEvalDef_8 c t' 0 (ℬ.β f) / aux_sym_416 c t' ℬ.D =
      mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D := by
    intro f
    obtain ⟨-, h_step_52520, -⟩ := aux_sym_6589 f
    rw [eq_div_iff hAD, mul_comm, h_step_52520 _ (mul_div_cancel₀ _ hBD), eval_map]
    rfl
  have key : ∀ f (Z : optionDef_95 𝒜.W.natDegree M ζ → F),
      (∀ w, aux_sym_416 c t' ℬ.D * Z w = mvpolyPolyEvalDef_8 c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = mvpolyPolyEvalDef_8 c t ϑ (𝒜.z f i) /
          aux_sym_416 c t 𝒜.D := by
    intro f Z aux_sym_5944
    obtain ⟨h_step_29485, -, h_step_775⟩ := aux_sym_6589 f
    obtain ⟨h1, h2, h3, h4⟩ := h_step_775 Z aux_sym_5944
    simp only [hη, neg_zero] at h1 h2 h3
    have h_step_42864 : ((𝒜.β f).map (aux_sym_416 c t)).eval ϑ ≠ 0 := h_step_29485.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · rw [show 𝒜.W.natDegree - (j : ℕ) - 1 = 0 by omega,
          show 𝒜.W.natDegree - (j : ℕ) = 1 by omega, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    rintro (j | ⟨_ | i, j⟩ | ⟨⟩)
    · rw [hinl]
      split_ifs
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl]
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ h_step_42864 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_step_42864)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have aux_sym_5944 : ∀ f w, aux_sym_416 c t' ℬ.D *
      (mvpolyPolyEvalDef_8 c t' 0 (ℬ.z f w) / aux_sym_416 c t' ℬ.D) =
      mvpolyPolyEvalDef_8 c t' 0 (ℬ.z f w) := fun _ _ => mul_div_cancel₀ _ hBD
  have h_step_43670 : aux_sym_4157.ht (0 : F) ≤ C * J := by
    have h0 : aux_sym_4157.ht (0 : F) = 0 := by simp [aux_sym_4157.ht, Height.logHeight₁_zero]
    exact h0.le.trans ((div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans aux_sym_4395)
  refine hB F hd J c t' 0 a b hD hc h_step_15598 ?_ h_step_43670 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, aux_sym_4395, htJ _]
  · rw [mvpolyPolyEvalDef_8, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := h_step_9423 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => aux_sym_810 w (hzf w) (key (b w) _ (aux_sym_5944 (b w)) i)
  · exact fun v i => le_of_number_field_place_lem_2 v (hzi v) (key (a v) _ (aux_sym_5944 (a v)) i)
  · have h_step_27122 : (fun f => mvpolyPolyEvalDef_8 c t' 0 (ℬ.β f) / aux_sym_416 c t' ℬ.D) = _ :=
      funext h_step_9423
    rwa [h_step_27122]

end aux_sym_4781.AuxNs508
