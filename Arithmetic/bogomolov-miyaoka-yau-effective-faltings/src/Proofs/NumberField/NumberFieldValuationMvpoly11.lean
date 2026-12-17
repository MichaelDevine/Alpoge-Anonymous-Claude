import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomMem2

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField
open aux_sym_5167.AuxNs5216.AuxNs5170 aux_sym_5167.AuxNs5216.AuxNs2168

namespace aux_sym_5167.AuxNs4562

theorem aux_lem_31839 : AuxNs4701 := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ h_step_45035 hT
  obtain ⟨aux_sym_2202, a, ha, h_step_29599⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [AuxNs4000.auxDef_187] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := AuxNs5216.AuxNs5391 F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => aux_mem_lem_768 hπ w.1 O hO ha
  have h_step_49015 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_step_18087 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_step_13577 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.aux_sym_356 aux_sym_2202.1 b fun i => (aux_iff_lem_1306.1 (hx i).1).1
  have h_step_28292 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_step_28213⟩ := hx i
    rw [← (hc.aux_eq_lem_14933 i b hyb).2]
    exact h_step_49015 _ (aux_iff_lem_1306.1 hm).2 (by rwa [aux_eq_lem_15704] at h_step_28213)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.of_mvpoly_lem_173 (Δ.homogeneous j l') b hyb (h_step_45035 j l') (ha j l')
  obtain ⟨aux_sym_2136, h_step_38732⟩ := aux_iff_lem_1306.1 he
  rw [aux_eq_lem_15704] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ h_step_38732).2.2 hlt
  have h_step_41736 : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, aux_sym_4352⟩ := aux_iff_lem_1306.1 hrm
    have h_step_46878 := h_step_49015 _ aux_sym_4352 (by rwa [aux_eq_lem_15704] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, aux_lem_585 s hr1 aux_sym_2136, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_step_46878)).trans_lt hvu
  rcases h_step_29599 O (fun c h_step_14040 => h_step_49015 c (hT c h_step_14040).1 (hT c h_step_14040).2) j b hyb h_step_28292 with
    ⟨l', hl'⟩ | ⟨x', h_step_43394, h_step_11524⟩
  · exact absurd hl' (not_le.2 (h_step_41736 l'))
  have h_step_4305 := h_step_11524 l
  rw [← (hE l).2] at h_step_4305
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with h_step_37092
  have h_step_21305 := Δ.aux_sym_1705
  have h_step_46004 : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le h_step_43394 h_step_21305.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | h_step_22472
  · rw [hw0, pow_zero] at h_step_4305
    exact absurd h_step_4305 (not_le.2 h_step_46004)
  have h_step_31649 : x' ∈ O := (O.valuation_le_one_iff x').1 h_step_43394.le
  have h_step_36276 := hsub x' h_step_31649
  have hwx' := ideal_le_of_place_lem_3 w (h_step_13577 x' h_step_43394)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have aux_sym_10642 : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow h_step_21305.ne'] at h_step_4305
        exact (pow_eq_zero_iff h_step_22472.ne').1 (le_antisymm h_step_4305 zero_le)
      rw [(Valuation.zero_iff _).1 aux_sym_10642, aux_eq_zero_lem_891, map_zero, zero_pow h_step_22472.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have h_step_40182 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have h_step_54392 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ h_step_4305 zero_le
    have hq := hsub _ h_step_54392
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [aux_lem_531 π h_step_38732, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) h_step_40182]
          rw [aux_lem_585 π hq (pow_mem h_step_36276 _), aux_lem_531 π h_step_36276, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (h_step_18087 _ h_step_54392) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (ideal_lt_lem w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end aux_sym_5167.AuxNs4562
