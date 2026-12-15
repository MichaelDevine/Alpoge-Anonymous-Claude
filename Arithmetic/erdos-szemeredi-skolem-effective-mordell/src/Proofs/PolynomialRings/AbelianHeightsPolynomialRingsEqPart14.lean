module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_790 {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : mvpolyPolyDef_572 lam (rename Fin.castSucc p) = p := by
  unfold mvpolyPolyDef_572
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem polynomial_rings_exists_lem_90 {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
    (hmono : ∀ a k k', k ≤ k' → Q k a → Q k' a) (h : ∀ a ∈ t, ∃ k, Q k a) :
    ∃ K, ∀ a ∈ t, Q K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b t hb ih =>
    obtain ⟨K, hK⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨k, hk⟩ := h b (Finset.mem_insert_self b t)
    refine ⟨max K k, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hmono _ _ _ (le_max_right _ _) hk
    · exact hmono _ _ _ (le_max_left _ _) (hK c hc)

private theorem polynomial_rings_mem_of_ideal_lem_14 {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem polynomial_rings_eq_lem_6550 : IsArtinGaloisEqPred1050 := by
  intro hsep hchar h_step_hyp_22504 h_exists_hyp_278 n ρ core_arithmetic_eq_lem_11594 hI
  classical
  obtain ⟨P, h_step_hyp_5310, h_step_hyp_59952⟩ := hchar n (Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594)) hI
  have hPprime : P.IsPrime := h_step_hyp_5310.1.1
  have hIP : Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594) ≤ P := h_step_hyp_5310.1.2
  obtain ⟨s, hs⟩ := h_step_hyp_22504 n P hPprime h_step_hyp_59952
  obtain ⟨σ, h_step_hyp_49362, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594)) P h_step_hyp_5310
  obtain ⟨sumDef_264, h_step_hyp_52914, h_step_hyp_63220, h_step_hyp_45930, h_step_hyp_12694, h_step_hyp_34026, -⟩ := id hs
  have h_step_hyp_1722 : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left core_arithmetic_eq_lem_11594 hf))
  obtain ⟨k, hk⟩ := polynomial_rings_exists_lem_90 ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => polynomial_rings_mem_of_ideal_lem_14 hle h)
    (fun f hf => h_exists_hyp_278 n P s hs f (h_step_hyp_1722 f (List.mem_toFinset.1 hf)))
  have h_mem_hyp_3094 : ∀ e ∈ s.equations, mvpolyPolyDef_572 s.mvpolyPolyDef_320 e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact h_step_hyp_52914
    · exact h_step_hyp_63220 x hx
  obtain ⟨N, hN⟩ := polynomial_rings_exists_lem_90
    (insert s.degDef_2 (s.others.image s.mvpolyPolyDef_740))
    (fun N e => (σ * mvpolyPolyDef_572 s.mvpolyPolyDef_320 e) ^ N ∈ Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (h_mem_hyp_3094 e (by simpa [PolynomialRingsNs2026.equations] using he)))
  set M := pderiv (Fin.last n) s.degDef_2 * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with h_step_hyp_61278
  have hΔ : mvpolyPolyDef_572 s.mvpolyPolyDef_320 Δ =
      (mvpolyPolyDef_572 s.mvpolyPolyDef_320 (s.leading * s.denominator) ^ (k + 1) *
        (mvpolyPolyDef_572 s.mvpolyPolyDef_320 s.discriminant * mvpolyPolyDef_572 s.mvpolyPolyDef_320 M)) * σ := by
    simp only [h_step_hyp_61278, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_790]
    ring
  have hderiv : mvpolyPolyDef_572 s.mvpolyPolyDef_320 (pderiv (Fin.last n) s.degDef_2) ∉ P := by
    intro h
    apply h_step_hyp_34026
    rw [← sumDef_264.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ h_step_hyp_52914) (P.mul_mem_left _ h)
  have h_step_hyp_18654 : mvpolyPolyDef_572 s.mvpolyPolyDef_320 (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim h_step_hyp_45930 h_step_hyp_12694
  have h_step_hyp_33890 : mvpolyPolyDef_572 s.mvpolyPolyDef_320 M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact h_step_hyp_12694 (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, sumDef_264, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := polynomial_rings_mem_of_ideal_lem_14 (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [h_step_hyp_61278]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [PolynomialRingsNs2026.equations] using he)
    have hrw : mvpolyPolyDef_572 s.mvpolyPolyDef_320 Δ ^ N * mvpolyPolyDef_572 s.mvpolyPolyDef_320 e ^ N =
        (mvpolyPolyDef_572 s.mvpolyPolyDef_320 (s.leading * s.denominator) ^ (k + 1) *
          (mvpolyPolyDef_572 s.mvpolyPolyDef_320 s.discriminant * mvpolyPolyDef_572 s.mvpolyPolyDef_320 M)) ^ N *
        (σ * mvpolyPolyDef_572 s.mvpolyPolyDef_320 e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact h_step_hyp_18654 (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact h_step_hyp_34026 h
        · exact h_step_hyp_33890 h
    · exact h_step_hyp_49362 h

end Arithmetic2.AbelianHeights
