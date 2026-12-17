module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureFilterDistLe20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureFilterNs14

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs77

theorem aux_lem_6665 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {r r' o o' : ℝ}
    (h : AuxNs207.AuxNs5581 y r o) (hr : r ≤ r') (ho : o ≤ o') : AuxNs207.AuxNs5581 y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_740.mono hu hr, hd.trans ho⟩

theorem card_lem_68 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, AuxStruct302 w (Γ α)} {r o : ℝ} (h : ∀ α, AuxNs207.AuxNs5581 (F α) r o) :
    AuxNs207.AuxNs5581 (AuxStruct302.aux_decl_151 F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have h_step_6166 : ∀ α, AuxNs2909 fun ω => X ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, aux_sym_740 u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (h_step_6166 α)
  obtain ⟨u, hu, hd⟩ := aux_sym_10207.AuxNs1162.dist_le_of_list_lem _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem of_nnreal_lem_393 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : AuxNs207.AuxNs5581 y r o) (hp : AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := Γ) 1) r' o') :
    AuxNs207.AuxNs5581 (AuxNs207.nnreal_aux ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have h_step_47154 : dist u' (aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤ o' := by
    have : (AuxStruct302.aux_sym_8746 (w := w) (Γ := Γ) 1).Y X = aux_sym_9505 w.A.toAuxStruct53 X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤ ρ * o' := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h_step_47154 ρ.2
  exact (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add hd h1)

theorem log_of_finset_lem_2 {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) {aux_sym_2776 : ℝ} (h1 : 1 ≤ aux_sym_2776)
    (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (h_step_49230 : κ * (m + 1) * Real.log (3 * aux_sym_2776) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (Z := X) hX.1 hσ hδ hδ₁
    ((MeasureFilterNs8.log_le_of_finset_lem_2 hinj h1 hR X hX).trans h_step_49230)
  refine ⟨y, hy.range, ?_⟩
  have : (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 𝓔 N) 1).Y X = aux_sym_9505 w.A.toAuxStruct53 X := one_smul _ _
  rw [this]
  exact h_step_33282


set_option maxHeartbeats 800000 in
theorem nnreal_le_of_log_finset_lem_2 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (h_step_22233 : (m : ℝ) ≤ Θ) (h_step_14765 : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (h_step_36125 : (C : ℝ) ≤ Θ)
    (h_step_6329 : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (h_step_33088 : Real.log N ≤ Θ)
    {𝓔 : Finset (AuxStruct196 κ m → ℤ)} (hinj : Function.Injective (finsetDef_400 𝓔 N))
    (aux_sym_2965 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : AuxNs269, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : AuxNs269) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        AuxNs207.AuxNs5581 (AuxNs207.nnreal_aux (ρ' : ℝ≥0) id (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9197 : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have h_step_9480 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_step_8571 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_9480
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_24126 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_step_8571 hm1
  have h_step_10439 : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h_step_37502 : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_10439) (one_le_pow₀ h_step_24126)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have aux_sym_6804 : (0 : ℝ) < N := by linarith
  have h_step_8625 : Real.log sc.T ≤ Θ := (Real.log_le_log aux_sym_4786 h_step_37502).trans h_step_33088
  have h_step_15033 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_step_23845
  have h_step_34344 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
  obtain ⟨aux_sym_2776, h_step_15686⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← h_step_15686] at aux_sym_2965
  have aux_sym_10051 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ aux_sym_9197
  have h_step_19693 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_step_24126
  have h_step_38010 : 1 ≤ aux_sym_2776 := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [h_step_15686]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this aux_sym_10051) h_step_19693
  have h_step_27022 : Real.log (3 * aux_sym_2776) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * aux_sym_2776) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [h_step_15686, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have aux_sym_7858 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul h_step_22233 (Real.log_le_log (by linarith) h_step_36125) (Real.log_nonneg aux_sym_9197) h_step_23845.le
    have aux_sym_755 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow h_step_23845, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul h_step_36125 this (Real.log_nonneg h_step_24126) h_step_23845.le
    rw [e1]; nlinarith
  obtain ⟨σ, h_step_55035⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have h_step_41279 : 0 < σ := by rw [h_step_55035]; positivity
  have hσ : 1 ≤ σ := by rw [h_step_55035]; nlinarith
  have h_step_49230 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ σ ^ 2 := by
    have h_step_17229 : 0 ≤ Real.log (3 * aux_sym_2776) := Real.log_nonneg (by linarith)
    have aux_sym_5336 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by positivity) (by positivity)
    have aux_sym_5555 : Real.log (3 * aux_sym_2776) ≤ 3 * Θ ^ 2 := by
      have aux_sym_1323 : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left h_step_15033 (by positivity)
      have aux_sym_1492 : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have aux_sym_3657 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul aux_sym_5336 aux_sym_5555 h_step_17229 (by positivity)
    have aux_sym_9236 : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have aux_sym_1323 : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have aux_sym_1492 : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have aux_sym_4257 : σ ^ 2 = 4 * Θ ^ 4 := by rw [h_step_55035]; ring
      have aux_sym_9620 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, h_step_52427⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_52427]; positivity
  have hδ₁ : δ ≤ 1 := by rw [h_step_52427]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div h_step_41279.ne' hδ.ne', h_step_52427, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [h_step_55035, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, h_step_8625]
  have h_step_14704 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [h_step_55035]; ring
  have h_step_37854 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have h_step_5519 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have h_step_34892 : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_step_28799 : 0 ≤ δ := hδ.le
  have h_step_24349 : ∀ v : AuxNs269, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := aux_sym_10207.AuxNs1162.log_of_nnreal_finset_lem (w := w) hinj h_step_38010 aux_sym_2965 v (aux_sym_4323 v) hσ h_step_49230 hδ hδ₁
    have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
    have h_step_55678 : (0 : ℝ) ≤ ((aux_sym_4323 v : ℝ≥0) : ℝ) := (aux_sym_4323 v).2
    refine aux_lem_6665 h ?_ ?_
    · have aux_sym_5555 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul h_step_22233 hA h_step_37854 h_step_23845.le
      have aux_sym_3657 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul h_step_19795 aux_sym_5555 (by positivity) (by norm_num)
      nlinarith
    · have aux_sym_5336 : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right h_step_22233 h_step_28799
      have : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul h_step_19795 aux_sym_5336 (by positivity) (by norm_num)
      linarith
  have h_step_10874 : AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    aux_lem_6665 (log_of_finset_lem_2 (w := w) hinj h_step_38010 aux_sym_2965 hσ h_step_49230 hδ hδ₁) hA le_rfl
  have h_step_3706 : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← h_step_52427]
  have h_step_26633 : 0 < Θ ^ 4 := pow_pos h_step_23845 4
  refine ⟨fun v => aux_lem_6665 (h_step_24349 v) (by linarith) (by nlinarith), fun v ρ' h_step_39170 => ?_,
    aux_lem_6665 h_step_10874 (by nlinarith [pow_pos h_step_23845 3]) h_step_3706⟩
  have h := of_nnreal_lem_393 (ρ' : ℝ≥0) (h_step_24349 v) h_step_10874
  have h_step_22640 : (0 : ℝ) ≤ ρ' := by positivity
  refine aux_lem_6665 h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right h_step_39170 (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right h_step_39170 h_step_28799
    linarith

end aux_sym_10207.MeasureFilterNs14
