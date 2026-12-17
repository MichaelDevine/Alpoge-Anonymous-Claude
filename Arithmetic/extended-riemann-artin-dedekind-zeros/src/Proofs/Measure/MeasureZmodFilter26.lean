module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistLogLe15
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureFilterDist27
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Metric.DistNnrealFinsetEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs69

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem log_card_lem_5 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_step_21803 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : AuxNs26)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, AuxStruct302 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_step_48966 : D ≤ S) (h : ∀ α, AuxNs207.AuxNs243 (F α) R D o) :
    AuxNs207.AuxNs243 (AuxStruct302.aux_decl_151 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_step_33693 : ∀ α, AuxNs2909 fun o => X o α := fun α =>
    ((aux_iff_lem_1763 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_step_33693 α)
  choose u hu hdu using h'
  obtain ⟨v, aux_sym_6589, h_step_37899, -⟩ := dist_log_le_of_finset_lem w.aux_sym_8186 ω hS h_step_21803 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_step_48966) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at aux_sym_6589 h_step_37899
  refine ⟨v, aux_sym_6589, ?_⟩
  have hsum : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_step_35581 := dist_triangle v (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem of_zmod_nnreal_lem_94 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : AuxNs234 g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    AuxNs207.AuxNs243 (AuxStruct302.smul c (AuxNs207.aux_sym_254 g hg (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (wt α) (J α).toAuxStruct96.toAuxStruct302)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with h_step_15761
  set δ : ℝ := (G ^ 2)⁻¹ with h_step_52427
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_6804 : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_4939)
  have h_step_14704 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_48209 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have h_step_9385 : K ≤ G := by nlinarith
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ aux_sym_4939 h
  have aux_sym_5024 : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := aux_sym_5406 _ _ h
  have aux_sym_7803 : G ≤ G ^ 2 := by simpa using aux_sym_5406 1 2 (by norm_num)
  have h_step_10405 : 1 ≤ G ^ 2 := one_le_pow₀ aux_sym_4939
  have h_step_37597 : G ≤ G ^ 16 := by simpa using aux_sym_5406 1 16 (by norm_num)
  have hr : AuxNs207.AuxStruct74 (G ^ 16) (G ^ 2) δ :=
    { fld_1307 := by linarith
      fld_2679 := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans aux_sym_7803
      fld_526 := aux_sym_5406 2 16 (by norm_num)
      fld_780 := by  rw [← pow_mul]
      fld_1423 := le_of_eq (one_div _)
      fld_2776 := hδ1
      aux_sym_7314 := ⟨sc.ω, by rw [← pow_mul]; exact (aux_sym_5406 _ _ (by norm_num)).trans hΛ⟩ }
  have h_step_21301 : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := aux_sym_5024 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, AuxNs207.AuxNs243 (AuxStruct302.smul (wt α) (J α).toAuxStruct96.toAuxStruct302) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine AuxNs207.aux_lem_32701 (AuxNs207.aux_lem_31831 hr (wt α) (by linarith) aux_sym_7803 h_step_21301
      (fun X hX => (J α).toAuxStruct96.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw h_step_41509.le; linarith
    · have := mul_le_mul_of_nonneg_right hw h_step_41509.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have h_step_52494 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have h_step_13623 : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [aux_sym_5024 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [aux_sym_5024 2 16 (by norm_num), aux_sym_5024 13 16 (by norm_num)]
  have h2 := log_card_lem_5 (S := G ^ 16) (δ := δ) hr.fld_1307
    (by rw [one_div]; exact inv_anti₀ (by positivity) (aux_sym_5406 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (aux_sym_5406 _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := AuxNs207.aux_lem_9576 hg h2

  have hK0 : 0 ≤ K := by linarith
  have h_step_12590 : 0 ≤ K * G := mul_nonneg hK0 h_step_41509.le
  have h_step_7246 : 10 ^ 12 * G ≤ G ^ 2 := by simpa using aux_sym_5024 1 2 (by norm_num)
  have h_step_1954 : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using aux_sym_5024 0 2 (by norm_num)
  have h_step_4084 : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 h_step_41509.le]
  have h_step_42370 : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have h_step_2433 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have h_step_1467 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have h_step_30352 : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) h_step_14704
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have h_step_26616 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg aux_sym_6804 (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 h_step_26616 (mul_nonneg (by norm_num) hK0)) hL h_step_14704
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have h_step_16573 : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right h_step_9385 (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have h_step_53989 : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right h_step_9385 (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have aux_sym_8433 : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [aux_sym_5024 14 16 (by norm_num), aux_sym_5024 4 14 (by norm_num), aux_sym_5024 2 14 (by norm_num)]
  have h_step_30818 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg aux_sym_6804 (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) aux_sym_6804) h_step_26616) h_step_14704
    linarith
  have h4 := AuxNs207.aux_lem_31831 hr c (by linarith) h_step_1467 aux_sym_8433 h3
  refine AuxNs207.aux_lem_32701 h4 ?_ ?_ ?_
  · have := mul_nonneg aux_sym_6804 (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc h_step_30818
    linarith [aux_sym_5024 16 20 (by norm_num), aux_sym_5024 13 20 (by norm_num)]
  · have h_step_6769 : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN h_step_6769
    have h_step_33471 : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg aux_sym_6804 h_step_6769; linarith
    have := mul_le_mul_of_nonneg_right     hc h_step_33471
    have h_step_48583 : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     h_step_48583 aux_sym_6035.le
    have := mul_le_mul_of_nonneg_right     h1K aux_sym_6035.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem log_nnreal_le_lem_46 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AuxNs3805 sc (Q i) a) (v : AuxNs269),
      AuxNs207.AuxNs243 (AuxStruct302.smul (aux_sym_4323 v) (nnrealDef_22 (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (aux_sym_7357.aux_decl_302 sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ aux_sym_7601 κ m hm h_step_22233 h_step_14765 ϖ R h_step_24165 _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_14812 : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ h_step_36657 hk).trans aux_sym_7601).trans h_step_41943
  set K : ℝ := 2 * Θ ^ 2 with h_step_23840
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have aux_sym_10106 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := h_step_14812 6 (by norm_num)
    norm_num at aux_sym_10106 ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have h_step_8675 : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [h_step_23840]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right h_step_8675 (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := h_step_14812 8 (by norm_num)
  have aux_sym_4939 : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hE.fld_1990
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (AuxStruct196 κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [e, h_step_23840]
    have := mul_le_mul h_step_14765 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : AuxStruct196 κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have h_step_19795 : (aux_sym_4323 v : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have key : AuxNs207.AuxNs243 (AuxStruct302.smul (aux_sym_4323 v) (nnrealDef_22 (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact of_zmod_nnreal_lem_94 (Γ := aux_sym_2880 (κ := κ) Q) (fun α : AuxStruct196 κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        h_step_19795 zmodDef_267 (aux_lem_11283 aux_bijective_lem_32) hG hKG hΛ
    | some b =>
      exact of_zmod_nnreal_lem_94 (Γ := aux_sym_2880 (κ := κ) Q) (fun α : AuxStruct196 κ m => J α.2) _ K hK1 hcard hwt _
        h_step_19795 (aux_decl_229 b) (aux_lem_11283 (aux_bijective_lem_53 b)) hG hKG hΛ
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_54421 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_step_47700]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have h_step_50908 : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ aux_sym_4786 (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [h_step_23840]; ring
  have h_step_1806 : 72 * Θ ^ 4 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 2 := by
    unfold aux_sym_7357.aux_decl_302
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos aux_sym_4786 _
    have h_step_49867 : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast aux_sym_4786.le]; norm_num
    have h_step_44601 : Θ ≤ y := by
      have h_step_256 : Θ ^ 9 ≤ y ^ 9 := by rw [h_step_49867]; exact (pow_le_pow_right₀ h_step_36657 (by norm_num)).trans aux_sym_7601
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 h_step_256
    rw [Real.rpow_neg aux_sym_4786.le, ← hy, div_le_iff₀ aux_sym_4786, ← h_step_49867]
    have h_step_21241 : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) h_step_44601 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans h_step_21241
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact AuxNs207.aux_lem_32701 key h_step_54421 le_rfl (hsum.trans h_step_1806)

end aux_sym_10207.Filter.MeasureZmodNs69
