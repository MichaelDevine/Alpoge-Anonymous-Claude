module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem eq_of_mvpoly_lem_181 {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : mvpolyAlgHomAevalDef_12 lam (rename Fin.castSucc p) = p := by
  unfold mvpolyAlgHomAevalDef_12
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem mem_of_finset_lem_15 {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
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

private theorem aux_mem_lem_2236 {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem aux_lem_29311 : auxDef_6689 := by
  intro hsep hchar h_step_19888 h_step_32556 n ρ aux_sym_5141 hI
  classical
  obtain ⟨P, h_step_4667, h_step_53062⟩ := hchar n (Ideal.ofList (ρ ++ aux_sym_5141)) hI
  have hPprime : P.IsPrime := h_step_4667.1.1
  have hIP : Ideal.ofList (ρ ++ aux_sym_5141) ≤ P := h_step_4667.1.2
  obtain ⟨s, hs⟩ := h_step_19888 n P hPprime h_step_53062
  obtain ⟨σ, h_step_43696, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ aux_sym_5141)) P h_step_4667
  obtain ⟨aux_sym_4336, h_step_46855, h_step_55994, h_step_40553, h_step_11211, h_step_29983, -⟩ := id hs
  have h_step_1489 : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left aux_sym_5141 hf))
  obtain ⟨k, hk⟩ := mem_of_finset_lem_15 ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => aux_mem_lem_2236 hle h)
    (fun f hf => h_step_32556 n P s hs f (h_step_1489 f (List.mem_toFinset.1 hf)))
  have h_step_39958 : ∀ e ∈ s.equations, mvpolyAlgHomAevalDef_12 s.aux_sym_2463 e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact h_step_46855
    · exact h_step_55994 x hx
  obtain ⟨N, hN⟩ := mem_of_finset_lem_15
    (insert s.auxDef_5703 (s.others.image s.mvpolyDef_168))
    (fun N e => (σ * mvpolyAlgHomAevalDef_12 s.aux_sym_2463 e) ^ N ∈ Ideal.ofList (ρ ++ aux_sym_5141))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (h_step_39958 e (by simpa [AuxNs6050.equations] using he)))
  set M := pderiv (Fin.last n) s.auxDef_5703 * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with h_step_54219
  have hΔ : mvpolyAlgHomAevalDef_12 s.aux_sym_2463 Δ =
      (mvpolyAlgHomAevalDef_12 s.aux_sym_2463 (s.leading * s.denominator) ^ (k + 1) *
        (mvpolyAlgHomAevalDef_12 s.aux_sym_2463 s.discriminant * mvpolyAlgHomAevalDef_12 s.aux_sym_2463 M)) * σ := by
    simp only [h_step_54219, map_mul, map_pow, eq_of_mvpoly_lem_181]
    ring
  have hderiv : mvpolyAlgHomAevalDef_12 s.aux_sym_2463 (pderiv (Fin.last n) s.auxDef_5703) ∉ P := by
    intro h
    apply h_step_29983
    rw [← aux_sym_4336.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ h_step_46855) (P.mul_mem_left _ h)
  have h_step_16479 : mvpolyAlgHomAevalDef_12 s.aux_sym_2463 (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim h_step_40553 h_step_11211
  have h_step_29863 : mvpolyAlgHomAevalDef_12 s.aux_sym_2463 M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact h_step_11211 (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, aux_sym_4336, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := aux_mem_lem_2236 (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [h_step_54219]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [AuxNs6050.equations] using he)
    have hrw : mvpolyAlgHomAevalDef_12 s.aux_sym_2463 Δ ^ N * mvpolyAlgHomAevalDef_12 s.aux_sym_2463 e ^ N =
        (mvpolyAlgHomAevalDef_12 s.aux_sym_2463 (s.leading * s.denominator) ^ (k + 1) *
          (mvpolyAlgHomAevalDef_12 s.aux_sym_2463 s.discriminant * mvpolyAlgHomAevalDef_12 s.aux_sym_2463 M)) ^ N *
        (σ * mvpolyAlgHomAevalDef_12 s.aux_sym_2463 e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact h_step_16479 (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact h_step_29983 h
        · exact h_step_29863 h
    · exact h_step_43696 h

end aux_sym_5167.aux_sym_6953
