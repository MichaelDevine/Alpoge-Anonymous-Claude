import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter
open scoped NNReal Classical

namespace ValuationEventuallyNs

theorem finset_lem_3 (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : AuxNs188 S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have h_step_45916 : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ h_step_45916).mpr (hst.trans ((div_le_one₀ h_step_45916).mp h1))

theorem eq_zero_of_finset_lem_2 {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : AuxNs188 S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end ValuationEventuallyNs

open ValuationEventuallyNs in
theorem aux_lem_19904 : auxDef_10767 := by
  intro hSup hInt h_step_14542 K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, h_step_24651, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : AuxNs147 K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => h_step_14542 K _ _ (finset_lem_3 hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM aux_sym_398 using key
    have h_step_13727 : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), h_step_13727,
      mul_ne_zero h_step_13727 (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have h_step_2352 : ∀ᶠ τ : AuxNs147 K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => aux_lem_5260.aux_decl_448 _ _
    have h_step_8555 : ∀ᶠ τ : AuxNs147 K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => aux_lem_5260.aux_decl_448 _ _
    filter_upwards [eventually_all.mpr aux_sym_398, h_step_2352, h_step_8555, aux_lem_5260.aux_sym_256, (hSup K T T).2]
      with τ hτ h_step_53543 h_step_24743 h0 hpos
    have h_step_16490 := (hSup K T T).1 τ
    obtain ⟨a, h_step_22780, ha⟩ := h_step_16490.2.2.2.2 ⟨t₁, h_step_24651⟩
    have h_step_38173 : 0 < τ.aux_decl_213 T := hpos.2.mpr ⟨t₁, h_step_24651, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have h_step_18331 : a ∈ T₀ := Finset.mem_filter.mpr ⟨h_step_22780, ha0⟩
    have aux_sym_3753 : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.aux_decl_213 T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.aux_decl_213 T) := by
      intro s
      have h_step_22655 : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := h_step_53543 (⟨t, ht⟩, ⟨a, h_step_18331⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (h_step_16490.2.2.1 t ht) h_step_38173.le
      have hp := hτ (s, ⟨a, h_step_18331⟩) h_step_22655
      have hq := h_step_24743 (s, ⟨a, h_step_18331⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ h_step_38173, div_le_iff₀ h_step_38173, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, h_step_18331⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have h_step_54353 : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have h_step_12408 : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have h_step_31068 : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.aux_decl_213 T) := mul_le_mul h_step_31068 hX1 h_step_54353 hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.aux_decl_213 T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp h_step_38173.le)
              (mul_nonneg (Nat.cast_nonneg _) h_step_38173.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.aux_decl_213 T :=
              mul_le_mul hR1 (hX2 hna) h_step_54353 zero_le_one
          _ = τ.aux_decl_213 T := one_mul _
    rcases S.eq_empty_or_nonempty with h_step_35753 | aux_sym_8036
    · have hS0 : τ.aux_decl_213 S = 0 := by subst h_step_35753; simp [AuxNs147.aux_decl_213]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) h_step_16490.1, fun _ => h_step_16490.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 aux_sym_8036
      rw [he]
      exact aux_sym_3753 ⟨s, hs⟩
  · push Not at hT
    have hS := eq_zero_of_finset_lem_2 hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [aux_lem_5260.aux_sym_256] with τ h0
    have hS0 : τ.aux_decl_213 S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | aux_sym_8036
      · simp [AuxNs147.aux_decl_213]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 aux_sym_8036
        rw [he, hS a ha, h0, map_zero]
    have aux_sym_4786 := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using aux_sym_4786, fun _ => by simpa using aux_sym_4786⟩

end aux_sym_5167.AuxNs6225.aux_sym_170
