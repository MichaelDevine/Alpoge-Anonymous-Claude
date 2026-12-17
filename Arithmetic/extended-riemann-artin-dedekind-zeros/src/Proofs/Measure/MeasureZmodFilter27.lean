module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureFilterDist27
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Metric.DistNnrealFinsetEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem of_nnreal_lem_69 {w : aux_sym_9833.AuxNs1686} {u : w.A.M.F} {R : ℝ} (hu : aux_sym_740 u R) (t : ℝ≥0) :
    aux_sym_740 (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [aux_sym_10020.nnreal_eq_zero_lem_2, NNReal.coe_zero, zero_mul]
    exact AuxNs4126.aux_lem_21286
  · have aux_sym_9449 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [aux_sym_6440.aux_sym_10291 ht, neg_div, mul_div_cancel_left₀ _ aux_sym_9449.ne']
      exact h1
    · rw [aux_sym_6440.aux_sym_10291 ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ aux_sym_9449, mul_comm]
      exact ha

private theorem card_of_zmod_nnreal_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : AuxNs234 g) :
    AuxNs207.AuxNs5581 (AuxStruct302.smul c (AuxNs207.aux_sym_254 g hg (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (wt α) (J α).toAuxStruct96.toAuxStruct302)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have h_step_22154 : AuxNs2909 fun o => g (X o) := AuxNs207.aux_lem_24513 hg X hX
  have h_step_6166 : ∀ α, AuxNs2909 fun o => g (X o) α := aux_sym_9833.of_zmod_lem_169 (X := fun α o => g (X o) α) h_step_22154
  choose u hu hd using fun α => (J α).toAuxStruct96.approx _ (h_step_6166 α)
  refine ⟨c • aux_sym_4518 Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have aux_sym_903 : aux_sym_740 (aux_sym_4518 Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      sum_mem_of_finset_lem_15 (r := fun x a => aux_sym_740 x a) AuxNs4126.aux_lem_21286
        (fun x a y b hx hy => hx.box hy) (fun α _ => of_nnreal_lem_69 (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h_step_12408 : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (of_nnreal_lem_69 aux_sym_903 c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • aux_sym_4518 Finset.univ (fun α => wt α • u α))
      (c • aux_sym_4518 Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [aux_sym_10020.aux_sym_9889]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (aux_sym_4518 Finset.univ (fun α => wt α • u α)) (aux_sym_4518 Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := dist_sum_le_of_finset_lem_2 _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [aux_sym_10020.aux_sym_9889]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem nnreal_le_lem_88 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AuxNs3805 sc (Q i) a) (v : AuxNs269),
      AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (nnrealDef_22 (κ := κ) J v)) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ aux_sym_7601 κ m hm h_step_22233 h_step_14765 ϖ R h_step_24165 hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.aux_sym_7415.1.1
  have he0 : 0 < sc.e := sc.aux_sym_1729
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have h_step_2236 : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul h_step_14765 (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this h_step_22233 hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have h_step_19795 : (aux_sym_4323 v : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have h_step_55678 : (0 : ℝ) ≤ aux_sym_4323 v := (aux_sym_4323 v).2
  have hwt : ∀ α : AuxStruct196 κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have key : AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (nnrealDef_22 (κ := κ) J v))
      (aux_sym_4323 v * (Fintype.card (AuxStruct196 κ m) * (m : ℝ≥0) * sc.G)) (aux_sym_4323 v * (Fintype.card (AuxStruct196 κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact card_of_zmod_nnreal_lem_4 (Γ := aux_sym_2880 (κ := κ) Q) (fun α : AuxStruct196 κ m => J (Fin.rev α.2)) _ _ hwt _ zmodDef_267
        (aux_lem_11283 aux_bijective_lem_32)
    | some b =>
      exact card_of_zmod_nnreal_lem_4 (Γ := aux_sym_2880 (κ := κ) Q) (fun α : AuxStruct196 κ m => J α.2) _ _ hwt _ (aux_decl_229 b)
        (aux_lem_11283 (aux_bijective_lem_53 b))
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_41509 : 0 ≤ sc.G := by linarith
  have hR' : aux_sym_4323 v * (Fintype.card (AuxStruct196 κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ h_step_47700]
    have h1 : (aux_sym_4323 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (h_step_2236.trans h_step_41943) h_step_41509
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (aux_sym_4323 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have h_step_42058 : aux_sym_4323 v * (Fintype.card (AuxStruct196 κ m) * (m : ℝ≥0) * sc.e) ≤ aux_sym_7357.aux_decl_302 sc 2 := by
    rw [hcard]
    have h1 : (aux_sym_4323 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have aux_sym_4786 : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul h_step_2236 he he0.le aux_sym_4786.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg aux_sym_4786.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ aux_sym_7357.aux_decl_302 sc 2 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans h_step_42058⟩

end aux_sym_10207.Filter.MeasureZmodNs
