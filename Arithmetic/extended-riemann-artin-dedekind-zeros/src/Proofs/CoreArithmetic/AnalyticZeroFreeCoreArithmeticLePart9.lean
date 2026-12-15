module
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisPred10
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphPrime
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic222
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmod4
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEq

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3052

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → WittSubspaceNs8 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem core_arithmetic_le_lem_4442 {C : towerBound → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.convex_measure_eq_lem_52.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem artin_galois_le_lem_2864 {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (h_finrank_le_hyp_46 : L ≤ L') : coreArithmeticDef_620 τ L ≤ coreArithmeticDef_620 τ' L' := by
  unfold coreArithmeticDef_620
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h h_finrank_le_hyp_46 hL (by linarith)]

private theorem abelian_heights_prop_of_log_height_finrank_lem_6 {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (h_step_hyp_50318 : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (h_step_hyp_61992 : T ^ 41 ≤ Ω) (h_step_hyp_12472 : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have h_eq_hyp_5498 : 0 < T ^ 40 := pow_pos val_fld_2864 40
  have h_le_hyp_6364 : T ^ 41 = T * T ^ 40 := by ring
  have h_ne_zero_hyp_572 : 0 < Ω := lt_of_lt_of_le (pow_pos val_fld_2864 41) h_step_hyp_61992
  have hD0 : 0 < D := by nlinarith [pow_pos val_fld_2864 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ h_eq_hyp_5498]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [h_le_hyp_6364]
      have h_step_hyp_56208 : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_eq_hyp_5498]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [h_le_hyp_6364]; nlinarith [mul_pos h_ne_zero_hyp_572 h_eq_hyp_5498]
    linarith
  have matrix_linear_eq_lem_9940 : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_hyp_572, inv_mul_eq_div, le_div_iff₀ h_eq_hyp_5498]
    rw [h_le_hyp_6364] at h_step_hyp_61992
    nlinarith
  linarith

theorem core_arithmetic_prop_of_log_card_lem_24 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (h_step_hyp_14296 : ∀ α, 1 ≤ Ω α) (h_step_hyp_61992 : ∀ α, sc.T ^ 41 ≤ Ω α) (h_step_hyp_12472 : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (core_arithmetic_eq_lem_15176 : ∀ α, Real.log (v α) ≤ z)
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (G : towerBound → ST.CoreArithmeticNs2822)
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (X'' : towerBound → ∀ α, ZMod (q α))
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.IsZmodEqPred2 J fun α ω => X ω α)
        ((w.A.pl P).nu_2 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          artinGaloisDef_1214 ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.val_fld_3164.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.IsZmodEqPred2 J fun α ω => X ω α)
        ((w.A.pl P).nu_2 ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ artinGaloisDef_1214 ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_4958 : MatrixLinearNs1134 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU
  have hG : MatrixLinearNs1134 G := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU
  have h_step_hyp_4644 : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298
      (((convex_measure_iff_lem_316 (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp val_fld_4958).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_le_hyp_10292 : MatrixLinearNs1134 fun ω α => X ω α := by
    have h2 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 val_fld_4958 e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        mvpoly_poly_eq_lem_28 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, mvpoly_poly_eq_lem_28, hX]
    rw [h3] at h2
    exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h2
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun ω => X ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => X ω α)).mp h_le_hyp_10292).1 α
  have h_exp_le_hyp_16 := fun α => zmod_prop_lem_4 (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (h_step_hyp_14296 α) (h_step_hyp_4644 α)
  choose C Y' hCf h_step_hyp_44032 h_step_hyp_34908 h_step_hyp_2000 h_step_hyp_10006 cf cg hcf hcg using h_exp_le_hyp_16
  have h_step_hyp_18028 : ∀ α, Loc (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (h_step_hyp_4644 α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => core_arithmetic_le_lem_4442 ((h_step_hyp_18028 α).convex_measure_eq_lem_7476 (hCf α))
  choose M hM using hM
  let MatrixLinearNs730 : ∀ α, towerBound → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have h_step_hyp_31332 : ∀ α, IsConvexMeasureEqPred184 (MatrixLinearNs730 α) (C α) := fun α ω ω' h => Fin.ext h
  have h_le_hyp_6648 : ∀ α, IsConvexMeasureEqPred184 (C α) (MatrixLinearNs730 α) := fun α ω ω' h => congrArg Fin.val h
  have h_step_hyp_27400 : ∀ α, IsConvexMeasureEqPred184 (MatrixLinearNs730 α) (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => h_step_hyp_31332 α ω ω' (hCf α ω ω' h)
  let MvpolyPolyStruct214 : ∀ α, towerBound → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have h_ideal_le_hyp_20 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    abelian_heights_prop_of_log_height_finrank_lem_6 hT (by exact_mod_cast P.prop.one_lt.le) hP (h_ideal_le_hyp_20.trans ST.prop_fld_1688)
      (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_hyp_61992 α) (h_step_hyp_12472 α) (ST.prop_fld_600 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_lt_hyp_780 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_step_hyp_14018 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.prop_fld_600 α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_step_hyp_26740 : (1 : ℝ) ≤ ST.h := h_ideal_le_hyp_20.trans ST.prop_fld_1688
    have h_le_hyp_6364 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 h_step_hyp_26740
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 h_le_hyp_6364
      nlinarith [h_lt_hyp_780 α]
    linarith
  have h_log_le_hyp_998 : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have diff_on_diff_exists_lem_8 : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (h_lt_hyp_780 α) (h_step_hyp_14018 α)
    linarith [hq α]
  have hφ : ∀ α, dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (MatrixLinearNs730 α)))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Y' α))) ≤ 2 * coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (MatrixLinearNs730 α)) =
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (C α)) :=
      convex_measure_eq_lem_5488 (fun ω ω' h => by
          simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h_step_hyp_31332 α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h_le_hyp_6648 α ω ω' h.2⟩)
    have e2 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Y' α)) =
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      convex_measure_eq_lem_5488 (fun ω ω' h => by
          simp only [mvpoly_poly_eq_lem_28, MvpolyPolyStruct214, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [mvpoly_poly_eq_lem_28, MvpolyPolyStruct214, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := core_arithmetic_prop_of_zmod_lem_36 w.A.toConvexMeasureNs210 (h_step_hyp_4644 α) (C α) (Y' α) (hCf α) (h_step_hyp_34908 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (artin_galois_le_lem_2864 (by positivity) (hτ α) hτ2 (h_log_le_hyp_998 α) (diff_on_diff_exists_lem_8 α)) (by norm_num))
  have h_step_hyp_8814 : w.IsZmodEqPred2 ST.val_fld_1388 (fun α ω => X ω α) = w.IsZmodEqPred2 J (fun α ω => X ω α) := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, ST.sum_eq_lem_1426]
  have h_step_hyp_38588 : w.IsZmodZmodEqPred12 J (fun _ => 1) (fun α ω => X ω α) = w.IsZmodEqPred2 J (fun α ω => X ω α) := by
    simp only [CombinatoricsGraphNs232.IsZmodZmodEqPred12, CombinatoricsGraphNs232.IsZmodEqPred2, one_smul]
  have hy0 : (w.IsZmodEqPred2 J (fun α ω => X ω α)).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_38588 ▸ w.combinatorics_graph_eq_zero_of_zmod_lem_8 J (fun _ => 1) h_le_hyp_10292
  have hy : ConvexMeasureConeNs2 (fun ω α => X ω α) (w.IsZmodEqPred2 J (fun α ω => X ω α)) := h_step_hyp_38588 ▸ w.combinatorics_graph_eq_of_zmod_lem_94 J (fun _ => 1) h_le_hyp_10292
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    artin_galois_prop_of_log_card_lem_4 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz (fun α ω => X ω α) h_le_hyp_10292
  have h_le_hyp_1724 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.val_fld_3164.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.val_fld_3164.e * sc.T) ≤
      tensorLiouvilleDef_126 (w.IsZmodEqPred2 J (fun α ω => X ω α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (MatrixLinearNs730 α)) := by
    intro α
    have h_step_hyp_52250 : Loc (MatrixLinearNs730 α) := (h_step_hyp_18028 α).convex_measure_eq_lem_7476 (h_step_hyp_27400 α)
    have hH : H (MatrixLinearNs730 α) ≤ ST.val_fld_3164.T := by
      have a1 := log_card_sum_le_lem_82 (h_step_hyp_18028 α) (h_step_hyp_27400 α)
      have a2 := (h_step_hyp_4644 α).H
      rw [a2] at a1
      rw [ST.val_fld_3396.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (h_mem_hyp_2086 α).ne' (h_lt_hyp_780 α).ne'] at a1
      linarith [diff_on_diff_exists_lem_8 α]
    have := w.card_le_lem_298 ST.val_fld_1388 (fun α ω => X ω α) h_step_hyp_7040 (MatrixLinearNs730 α) h_step_hyp_52250 hH
    rw [h_step_hyp_8814, ST.val_fld_3396.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (artin_galois_prop_lem_1414 ST s₀).2 G hG
  have hI : IsArtinGaloisEqPred1330 w.A := fun ℓ x x' hx hx' => convex_measure_eq_lem_1334 w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have h_step_hyp_23866 : ∀ α, Indep (MatrixLinearNs730 α) (fun ω => X'' ω α) := fun α =>
    (h_step_hyp_44032 α).mono (h_step_hyp_31332 α) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have hXY : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact h_step_hyp_10006 α
  have h_step_hyp_13808 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (Y' α)) (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], h_step_hyp_34908 α ω ω' ?_⟩
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_step_hyp_12896 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := h_step_hyp_2000 α ω ω' (by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have h_le_hyp_11556 : ∀ α, IsConvexMeasureEqPred184 (MvpolyPolyStruct214 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [MvpolyPolyStruct214] at h ⊢
    simp only [h]
  have key := combinatorics_graph_prop_of_prime_lem_8 hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) MatrixLinearNs730 MvpolyPolyStruct214 G hU h_step_hyp_27400 h_step_hyp_23866 hXY h_step_hyp_13808 h_step_hyp_12896 h_le_hyp_11556 hφ hy0 hy h_le_hyp_1724 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have h_step_hyp_16344 : coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold coreArithmeticDef_1216
    congr 1; funext α; congr 1
    exact convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, MvpolyPolyStruct214, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, MvpolyPolyStruct214, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [h_step_hyp_16344] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_step_hyp_16176 hK
  linarith

end AnalyticZeroFree
