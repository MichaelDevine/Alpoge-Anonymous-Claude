import Proofs.WittVector.WittMvpolyPoly64
import Proofs.MvPolynomial.MvpolyPolyRingHomEq47

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 Polynomial NumberField

theorem mvpoly_aeval_eq_lem_104 {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    {τ : MvPolynomial (Fin N) ℤ} (hτ : mvpolyCoeffAevalDef_4 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    simp [Fin.prod_univ_succ, ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, aux_sym_4781.MvpolyPolyNs77.poly_coeff_eq_lem_4]
  have h0 : evalProdDef ε 0 = 1 := by
    rw [evalProdDef, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, evalProdDef ε i.succ = 0 := fun i => by
    simp [evalProdDef, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem aux_sym_810 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem le_of_number_field_place_lem_2 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem of_mvpoly_poly_lem_113 {γ σ ν ζ φ : Type} {𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : AuxNs3197 γ (σ ⊕ Option ν) (optionDef_95 𝒜.W.natDegree M ζ) φ} {d e : ℕ} {δ C : ℝ}
    (hE : 0 < E) (het : 𝒜.AuxNs6535 I) (hτ : mvpolyCoeffAevalDef_4 E τ) (hℬ : MvpolyPolyOptionStruct 𝒜 M τ ℬ)
    (h : ℬ.numberFieldPlaceMvpolyDef_38 I d e δ C) : 𝒜.numberFieldPlaceMvpolyDef_38 I d e δ C := by
  intro r hr
  obtain ⟨ρ, hρ, hB⟩ := h r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc h_step_15598 htJ aux_sym_4395 h_step_31870 hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_step_4185 : (𝒜.W.map (aux_sym_416 c t)).eval ϑ = 0 := by
    rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (aux_sym_416 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact het F c t ϑ hc h_step_31870 hW
  have hN : 0 < 𝒜.W.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [mvpolyPolyEvalDef_8, (𝒜.monic.natDegree_eq_zero).1 h0, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := mvpoly_aeval_eq_lem_104 hN hE hτ F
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
  have hAD : aux_sym_416 c t 𝒜.D ≠ 0 := h_step_31870
  have h_step_9423 : ∀ f, mvpolyPolyEvalDef_8 c t' 0 (ℬ.β f) / aux_sym_416 c t' ℬ.D =
      mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D := by
    intro f
    obtain ⟨-, h_step_52520, -⟩ := aux_sym_6589 f
    have h := h_step_52520 (mvpolyPolyEvalDef_8 c t' 0 (ℬ.β f) / aux_sym_416 c t' ℬ.D)
        (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : optionDef_95 𝒜.W.natDegree M ζ → F),
      (∀ w, aux_sym_416 c t' ℬ.D * Z w = mvpolyPolyEvalDef_8 c t' 0 (ℬ.z f w)) → ∀ w,
        Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = mvpolyPolyEvalDef_8 c t ϑ (𝒜.z f i) /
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
  have aux_sym_5944 : ∀ f w,
      aux_sym_416 c t' ℬ.D * (mvpolyPolyEvalDef_8 c t' 0 (ℬ.z f w) / aux_sym_416 c t' ℬ.D) =
        mvpolyPolyEvalDef_8 c t' 0 (ℬ.z f w) := fun f w => mul_div_cancel₀ _ hBD
  have h_step_43670 : aux_sym_4157.ht (0 : F) ≤ C * J := by
    have h0 : aux_sym_4157.ht (0 : F) = 0 := by simp [aux_sym_4157.ht, Height.logHeight₁_zero]
    rw [h0]
    exact (div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans aux_sym_4395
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
  · rwa [show (fun f => mvpolyPolyEvalDef_8 c t' 0 (ℬ.β f) / aux_sym_416 c t' ℬ.D) = _ from
      funext h_step_9423]

end aux_sym_4781.aux_sym_5760
