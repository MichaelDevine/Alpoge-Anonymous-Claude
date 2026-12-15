import Proofs.WittSubspace.WittSubspaceNs626WittSubmoduleWitt
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs934ProdMem218

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville Polynomial NumberField

theorem mvpoly_poly_eq_lem_1994 {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    {τ : MvPolynomial (Fin N) ℤ} (hτ : WittMvpolyPolyStruct34 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    simp [Fin.prod_univ_succ, ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, ExplicitBounds.CombinatoricsGraphNs934.coeff_eq_lem_192]
  have h0 : derivProdDef ε 0 = 1 := by
    rw [derivProdDef, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, derivProdDef ε i.succ = 0 := fun i => by
    simp [derivProdDef, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem fin_place_ideal_le_lem {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem witt_subspace_le_of_inf_place_lem_4 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem witt_subspace_prop_of_mvpoly_poly_lem_340 {γ σ ν ζ φ : Type} {𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : WittSubspaceNs526 γ (σ ⊕ Option ν) (matrixDef_596 𝒜.W.natDegree M ζ) φ} {d e : ℕ} {δ C : ℝ}
    (hE : 0 < E) (het : 𝒜.ConvexMeasureNs2102 I) (hτ : WittMvpolyPolyStruct34 E τ) (hℬ : MvpolyPolyStruct248 𝒜 M τ ℬ)
    (h : ℬ.IsInfPlaceFinPlaceDiscrExistsPred2 I d e δ C) : 𝒜.IsInfPlaceFinPlaceDiscrExistsPred2 I d e δ C := by
  intro r hr
  obtain ⟨ρ, hρ, hB⟩ := h r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc h_step_hyp_17692 htJ val_fld_2606 h_finrank_ne_zero_hyp_2 hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_step_hyp_4764 : (𝒜.W.map (mvpolyPolyDef_56 c t)).eval ϑ = 0 := by
    rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (mvpolyPolyDef_56 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact het F c t ϑ hc h_finrank_ne_zero_hyp_2 hW
  have hN : 0 < 𝒜.W.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [mvpolyPolyDef_1012, (𝒜.monic.natDegree_eq_zero).1 h0, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := mvpoly_poly_eq_lem_1994 hN hE hτ F
  have hBD : mvpolyPolyDef_56 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_finrank_ne_zero_hyp_2 h_step_hyp_4764 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have core_arithmetic_eq_lem_15176 := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at core_arithmetic_eq_lem_15176
  rw [ht't] at core_arithmetic_eq_lem_15176
  simp only [show t' (.inr none) = ϑ from rfl] at core_arithmetic_eq_lem_15176
  obtain ⟨u, hu, -, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_15176
  have hη : (𝒜.W.map (mvpolyPolyDef_56 c t)).eval ϑ * u = 0 := by rw [h_step_hyp_4764, zero_mul]
  have hAD : mvpolyPolyDef_56 c t 𝒜.D ≠ 0 := h_finrank_ne_zero_hyp_2
  have h_step_hyp_10732 : ∀ f, mvpolyPolyDef_1012 c t' 0 (ℬ.β f) / mvpolyPolyDef_56 c t' ℬ.D =
      mvpolyPolyDef_1012 c t ϑ (𝒜.β f) / mvpolyPolyDef_56 c t 𝒜.D := by
    intro f
    obtain ⟨-, h_eq_hyp_9166, -⟩ := core_arithmetic_eq_lem_15176 f
    have h := h_eq_hyp_9166 (mvpolyPolyDef_1012 c t' 0 (ℬ.β f) / mvpolyPolyDef_56 c t' ℬ.D)
        (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : matrixDef_596 𝒜.W.natDegree M ζ → F),
      (∀ w, mvpolyPolyDef_56 c t' ℬ.D * Z w = mvpolyPolyDef_1012 c t' 0 (ℬ.z f w)) → ∀ w,
        Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = mvpolyPolyDef_1012 c t ϑ (𝒜.z f i) /
            mvpolyPolyDef_56 c t 𝒜.D := by
    intro f Z IsConvexMeasureExistsPred82
    obtain ⟨h_mem_hyp_2256, -, h_sum_hyp_2⟩ := core_arithmetic_eq_lem_15176 f
    obtain ⟨h1, h2, h3, h4⟩ := h_sum_hyp_2 Z IsConvexMeasureExistsPred82
    simp only [hη, neg_zero] at h1 h2 h3
    have h_ne_zero_hyp_1570 : ((𝒜.β f).map (mvpolyPolyDef_56 c t)).eval ϑ ≠ 0 := h_mem_hyp_2256.ne_zero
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
        exact Or.inr (Or.inl (mul_left_cancel₀ h_ne_zero_hyp_1570 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_ne_zero_hyp_1570)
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
  have IsConvexMeasureExistsPred82 : ∀ f w,
      mvpolyPolyDef_56 c t' ℬ.D * (mvpolyPolyDef_1012 c t' 0 (ℬ.z f w) / mvpolyPolyDef_56 c t' ℬ.D) =
        mvpolyPolyDef_1012 c t' 0 (ℬ.z f w) := fun f w => mul_div_cancel₀ _ hBD
  have h_eq_hyp_7622 : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    rw [h0]
    exact (div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans val_fld_2606
  refine hB F hd J c t' 0 a b hD hc h_step_hyp_17692 ?_ h_eq_hyp_7622 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, val_fld_2606, htJ _]
  · rw [mvpolyPolyDef_1012, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := h_step_hyp_10732 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => fin_place_ideal_le_lem w (hzf w) (key (b w) _ (IsConvexMeasureExistsPred82 (b w)) i)
  · exact fun v i => witt_subspace_le_of_inf_place_lem_4 v (hzi v) (key (a v) _ (IsConvexMeasureExistsPred82 (a v)) i)
  · rwa [show (fun f => mvpolyPolyDef_1012 c t' 0 (ℬ.β f) / mvpolyPolyDef_56 c t' ℬ.D) = _ from
      funext h_step_hyp_10732]

end ExplicitBounds.WittSubspaceNs626
