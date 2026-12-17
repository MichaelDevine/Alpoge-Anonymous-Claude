import Proofs.Measure.MeasureFinrankFilter

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

section h_step_39415
variable {B : Type} [Fintype B]

theorem measure_card_le_lem {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (aux_sym_8954 τ c' N') ≤ volume.real (aux_sym_8954 τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let aux_sym_3399 : Set (B → ℝ) := (fun x => x + e) ⁻¹' aux_sym_8954 τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have h_step_54295 : volume aux_sym_3399 = volume (aux_sym_8954 τ c N) := measure_preimage_add_right _ _ _
  have h_step_12496 : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : aux_sym_8954 τ c' N' ⊆ aux_sym_3399 ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (aux_le_lem_8792 τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (aux_sym_3399 ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (h_step_54295 ▸ measure_ne_lem_3 τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (aux_sym_8954 τ c' N') ≤ volume.real (aux_sym_3399 ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real aux_sym_3399 + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [h_step_12496, measureReal_def, h_step_54295, measureReal_def]

theorem measure_card_le_lem_8 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (auxDef_11378 B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have aux_sym_6589 := measure_card_le_lem_4 (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end h_step_39415

theorem aux_le_lem_1573 (b : ℕ) : 0 ≤ aux_sym_3048 b := by unfold aux_sym_3048; positivity

theorem aux_lem_28879 : auxDef_5509 := by
  intro B _ N s hN hs hsN
  unfold aux_sym_3048
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : auxDef_11378 B (N + s) ⊆ auxDef_11378 B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (measure_ne_lem_3 _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := measure_card_le_lem (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (measure_card_le_lem_8 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := measure_card_le_lem (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (measure_card_le_lem_8 hN hs hsN))

theorem aux_lem_10841 : auxDef_5256 := by
  intro aux_sym_10973 ι _ _ dep S
  have hC := aux_le_lem_1573 (aux_sym_5 dep)
  have aux_sym_989 : (0 : ℝ) ≤ (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨measure_prod_le_lem (AuxNs3110.aux_le_lem_73 S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.aux_sym_2120
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.aux_sym_4008 ▸ S.aux_le_lem_3918
  have h_step_20824 : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) / S.P.N ≤
      (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_step_1445 : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_step_20824.trans (AuxNs3110.card_le_lem_126 S))
    linarith
  refine (measure_card_le_lem_2 (AuxNs3110.aux_le_lem_73 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [AuxNs3110.aux_lem_32595 (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((aux_sym_10973 (aux_sym_9450.aux_sym_384 dep) _ _ hN aux_sym_989 h_step_1445).1.trans ?_) S.aux_lt_lem_1261.le
  unfold aux_sym_10311
  rw [mul_assoc]
  gcongr

theorem aux_lem_24360 : auxDef_6394 := by
  intro aux_sym_10973 ι _ _ dep S
  have hC := aux_le_lem_1573 (aux_sym_5 dep)
  have aux_sym_989 : (0 : ℝ) ≤ (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℕ) : ℝ) with h_step_48490
  set s := 4 * b * S.P.Δ with hs
  have hN := S.aux_sym_2120
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.aux_sym_4008]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [AuxNs3110.card_le_lem_126 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)) ≤
      volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) :=
    measure_le_lem_7 le_rfl (by linarith)
  refine ⟨volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)),
    measure_prod_le_lem (AuxNs3110.aux_le_lem_73 S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (aux_sym_10973 (aux_sym_9450.aux_sym_384 dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : aux_sym_3048 (aux_sym_5 dep) * (s / (S.P.N - s)) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)) ≤
      aux_sym_3048 (aux_sym_5 dep) * (8 * b * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := by gcongr
  have e : auxDef_8745 (aux_sym_5 dep) = aux_sym_3048 (aux_sym_5 dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem aux_lem_26531 : auxDef_6464 := by
  intro aux_sym_10973 ι _ _ dep S τ c hτ
  have hC := aux_le_lem_1573 (aux_sym_5 dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.aux_le_lem_3918]
  have hε := S.ok.ε_pos
  have aux_sym_8131 := (aux_sym_10973 (aux_sym_9450.aux_sym_384 dep) S.P.N (4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) S.aux_sym_2120
    (by positivity) (by linarith [AuxNs4360.card_le_lem_95 S, S.aux_sym_2120])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by
    rw [S.ok.aux_sym_4008, div_eq_iff S.aux_sym_2120.ne']
    ring
  rw [ratio] at aux_sym_8131
  have aux_sym_9348 := mul_le_mul_of_nonneg_left aux_sym_8131 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (AuxNs4360.measure_le_lem_11 S)
    (show 0 ≤ aux_sym_3048 (aux_sym_5 dep) * (4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) by positivity)
  have e : auxDef_611 (aux_sym_5 dep) = 8 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * aux_sym_3048 (aux_sym_5 dep) := rfl
  rw [e]
  unfold AuxNs4360.aux_sym_9299
  linarith

theorem aux_lem_6395 : auxDef_5771 := by
  intro aux_sym_8131 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ auxDef_611 (aux_sym_5 dep) := by
    unfold auxDef_611; have := aux_le_lem_1573 (aux_sym_5 dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.aux_lt_lem_442
  have count := mul_le_mul_of_nonneg_right (measure_card_le_lem_2 (w := fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => AuxNs3110.aux_le_lem_73 S _) hτ.1 c S.P.N) (aux_sym_7861.aux_sym_10201 (S.aux_decl_164 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (AuxNs4360.aux_le_lem_3733 h)).2 (measureReal_nonneg (μ := volume)
    (s := aux_sym_8954 τ (c + Fintype.card (aux_sym_9450.aux_sym_384 dep)) (S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep))))
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have aux_sym_3679 := (AuxNs4360.aux_le_lem_4711 S τ hc (N₁ := S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep)) (by linarith)).trans
    (aux_sym_8131 dep S τ c' hτ)
  have small : auxDef_611 (aux_sym_5 dep) * S.P.ε * S.X.aux_sym_7933 S.P ≤ auxDef_611 (aux_sym_5 dep) * 1 * S.X.aux_sym_7933 S.P := by
    gcongr; exact AuxNs4360.aux_le_lem_3439 S
  have bound : AuxNs4360.aux_sym_9299 S τ (c + Fintype.card (aux_sym_9450.aux_sym_384 dep))
      (S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep)) ≤ (2 + auxDef_611 (aux_sym_5 dep)) * S.X.aux_sym_7933 S.P := by
    linarith [AuxNs4360.aux_le_lem_319 S τ c']
  have aux_sym_9348 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold auxDef_10824
  unfold AuxNs4360.aux_sym_9299 AuxNs4360.aux_sym_4293 AuxNs2746.prodDef_64 at *
  rw [aux_eq_lem_4150] at count
  linarith

end aux_sym_5167.E.aux_sym_5792
