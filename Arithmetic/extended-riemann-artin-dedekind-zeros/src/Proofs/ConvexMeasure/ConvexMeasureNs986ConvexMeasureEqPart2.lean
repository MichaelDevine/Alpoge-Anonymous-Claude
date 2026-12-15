module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.AnalyticZeroFreeFlatConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

section h_step_hyp_23142

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_eq_lem_288 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : ZmodLogZmodStruct w sc n a) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) : ∃ ζ' : ZmodLogZmodStruct w sc n b, ζ'.toConvexMeasureNs1988 = ζ.toConvexMeasureNs1988 ∧ ConvexMeasureNs1482.AbsZmodStruct2 ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem zmod_eq_lem_254 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, ConvexMeasureNs1988 w (ZMod (Q s))) :
    MatrixLinearExpansionNs (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i)))) (ConvexMeasureNs1988.coreArithmeticDef_34 F) 0 := by
  intro X hX
  have hZ' := (convex_measure_iff_lem_316 (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨convex_measure_eq_lem_3976 ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := convex_measure_eq_lem_4132 hK hmem
  have hL : (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i)))).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X = core_arithmetic_prop_lem_1546 Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end h_step_hyp_23142

section h_step_hyp_9428

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_eq_lem_2746 (K : σ → AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (convexMeasureDef_368 θ K α).convex_measure_eq_lem_2594 h η = fun m μ => min (convexMeasureDef_770 h η K α m μ) θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_368, convexMeasureDef_770]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_eq_lem_2942 {K P : σ → AbelianHeightsNs136} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).convex_measure_eq_lem_2594 h η = fun m μ => convexMeasureDef_770 h η K α m μ - θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_770]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma convex_measure_eq_of_mono_lem {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (core_arithmetic_eq_zero_lem_46 : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp [h3 j k hj, core_arithmetic_eq_zero_lem_46]
  · exact h4 j k fun h => coeff_ne_zero_of_val_lem (by simp [h, core_arithmetic_eq_zero_lem_46])

private lemma convex_measure_eq_lem_952 (P : AbelianHeightsNs136) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (core_arithmetic_eq_zero_lem_46 : f 0 = 0) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => f (P j k)) h η = fun j μ => f (AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η j μ) := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs <;> simp [core_arithmetic_eq_zero_lem_46]

private lemma log_exp_le_lem_202 (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma sqrt_le_lem_84 {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have core_arithmetic_le_lem_1142 : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [core_arithmetic_le_lem_1142]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end h_step_hyp_9428

theorem log_zmod_le_lem_16 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → AbelianHeightsNs136} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s : ℝ} (θ : ℝ≥0) (u : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P' α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η K α),
      MatrixLinearExpansionNs u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    WittSubspaceNs42 u R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₁ α) (convexMeasureDef_770 h η P' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_hyp_30626)) + 20 ≤ S₁ → D ≤ MatrixLinearNs1250 / 10 ^ 9 →
    ∃ st : AbelianHeightsNs16 w sc h η (Sum.elim (convexMeasureDef_368 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log MatrixLinearNs1250)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_hyp_30626)) + 20) (o + (20 + 4 * θ) * h_step_hyp_30626) (ε + ConvexMeasureNs1482.convexMeasureDef_656 sc),
      st.y = ConvexMeasureNs1482.IsZmodZmodPropPred10 θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s θ u
    hT _ hSup hK _ hP h_ne_zero_hyp_2022 h_le_hyp_10488 hKP _ hcard hUT hlo _ matrix_linear_eq_lem_13028 h_mem_hyp_3974 deriv_card_coeff_prop_lem h_ideal_hyp_46 _ h_step_hyp_25224 _ h_le_hyp_5302 _ _ h_step_hyp_47996 h_le_hyp_12670 log_height_finrank_le_lem_62 _ _ _ _ _
    h_card_lt_hyp hs1 hsS h_step_hyp_59286 hRS hR' h_mem_hyp_3828
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ val_fld_5822
  have h_step_hyp_48878 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [h_ideal_hyp_46 α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), h_ideal_hyp_46 α, deriv_coeff_nat_deg_le_lem_6 10]
  have h_eq_hyp_4680 : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), h_le_hyp_5302 α, deriv_coeff_nat_deg_le_lem_6 c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), h_step_hyp_25224 α, deriv_coeff_nat_deg_le_lem_6 10]
    linarith
  have h_log_le_hyp_152 : ∀ α, zc ≤ Real.log (qx α) := fun α => (deriv_card_coeff_prop_lem α).trans (Real.log_le_log (pos _) (h_eq_hyp_4680 α))
  have h_log_exp_le_hyp_4 : ∀ α, zc ≤ Real.log (q α) := fun α => (h_log_le_hyp_152 α).trans (Real.log_le_log (pos _) (hxq α))
  have h_step_hyp_3952 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_hyp_3974 α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (h_step_hyp_3952 α)
  have h_step_hyp_43328 : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_mem_hyp_3974 α]
  have h_step_hyp_63064 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.ConvexMeasureNs1206 sc n fun j μ => f (convexMeasureDef_770 h η K α j μ)) := by
    intro f hf core_arithmetic_eq_zero_lem_46 hf1 α n _ h1 h2
    have := (hSup _ (convex_measure_eq_of_mono_lem (hK α) f hf core_arithmetic_eq_zero_lem_46 hf1)).1 n h1 h2
    rwa [convex_measure_eq_lem_952 _ _ _ f core_arithmetic_eq_zero_lem_46] at this
  have h_step_hyp_47166 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodLogZmodStruct w sc n (fun j μ => f (convexMeasureDef_770 h η K α j μ)), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro f hf core_arithmetic_eq_zero_lem_46 hf1 α n _ h1 h2
    have := (hSup _ (convex_measure_eq_of_mono_lem (hK α) f hf core_arithmetic_eq_zero_lem_46 hf1)).2 n h1 h2
    rwa [convex_measure_eq_lem_952 _ _ _ f core_arithmetic_eq_zero_lem_46] at this
  have h_step_hyp_31506 : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log val_fld_2864]
  choose Q₀ h_lt_hyp_814 h_step_hyp_16358 h_step_hyp_18970 using fun α => log_exp_le_lem_202 (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_lt_hyp_814 α).ne'⟩
  have h_step_hyp_42698 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← h_step_hyp_31506 _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (h_step_hyp_16358 α)
  have h_log_le_hyp_920 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_step_hyp_16358 α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have h_log_hyp_116 : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := h_step_hyp_18970 α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [h_mem_hyp_3974 α])
    linarith
  choose Q₂ h_step_hyp_11076 h_step_hyp_44760 h_step_hyp_50956 using fun α => log_exp_le_lem_202 (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(h_step_hyp_11076 α).ne'⟩
  have h_le_hyp_13348 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← h_step_hyp_31506 _ (pos _)]; exact h_step_hyp_44760 α
  have h_lt_hyp_2098 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_step_hyp_44760 α)
    rw [Real.log_exp] at this
    linarith [h_log_le_hyp_920 α]
  have h_log_hyp_568 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_log_hyp_116 α]
  have h_log_le_hyp_10 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_hyp_50956 α, h_log_hyp_116 α]
  have h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_hyp_568 α).trans hUT
  have h_log_le_hyp_482 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_le_hyp_10 α).trans hUT
  have h_mono_hyp_8 : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have h_mono_hyp_6 : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have h_mono_hyp_26 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have kappa10 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have h_mono_hyp_4 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have h_step_hyp_61426 : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have convexMeasureDef_562 : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have h_le_hyp_524 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have kappa6 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have h_le_hyp_2754 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η K α) := fun α =>
    (h_step_hyp_63064 id monotone_id rfl (fun _ hx => hx) α (q α) (h_le_hyp_12670 α) (h_step_hyp_3952 α)).some
  choose h_step_hyp_54638 h_step_hyp_42722 h_mem_hyp_1702 using fun α => ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT (h_step_hyp_43328 α) (J α)
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α => h_step_hyp_47166 _ h_mono_hyp_8 (by simp) h_step_hyp_61426 α (q α) (h_log_exp_le_hyp_4 α) (h_step_hyp_3952 α)
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α => h_step_hyp_47166 _ h_mono_hyp_6 (by simp) convexMeasureDef_562 α (qx α) (h_log_le_hyp_152 α) (hUx α)
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α => h_step_hyp_47166 _ h_mono_hyp_6 (by simp) convexMeasureDef_562 α (q α) (h_log_exp_le_hyp_4 α) (h_step_hyp_3952 α)
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α => h_step_hyp_47166 _ h_mono_hyp_26 (by simp) h_le_hyp_524 α (q α) (h_log_exp_le_hyp_4 α) (h_step_hyp_3952 α)
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α => h_step_hyp_47166 _ kappa10 (by simp) kappa6 α (q α) (h_log_exp_le_hyp_4 α) (h_step_hyp_3952 α)
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α => h_step_hyp_47166 _ h_mono_hyp_4 (by simp) h_le_hyp_2754 α (q α) (h_log_exp_le_hyp_4 α) (h_step_hyp_3952 α)
  have h_eq_hyp_4572 := ConvexMeasureNs1482.card_le_lem_336 (a := convexMeasureDef_770 h η K) h_ne_zero_hyp_2022 h_le_hyp_10488 hT hσ h_step_hyp_54638 h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 h_mem_hyp_1702 h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496 h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226
    h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 h_step_hyp_48878 h_step_hyp_42698 h_log_hyp
    (fun α => ⟨h_step_hyp_63064 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (h_log_le_hyp_920 α) (h_log_hyp_568 α),
      h_step_hyp_63064 _ h_mono_hyp_8 (by simp) h_step_hyp_61426 α (Q₀ α) (h_log_le_hyp_920 α) (h_log_hyp_568 α),
      h_step_hyp_63064 _ h_mono_hyp_6 (by simp) convexMeasureDef_562 α (Q₀ α) (h_log_le_hyp_920 α) (h_log_hyp_568 α)⟩)
    (fun α => ⟨h_step_hyp_63064 _ h_mono_hyp_26 (by simp) h_le_hyp_524 α (Q₀ α) (h_log_le_hyp_920 α) (h_log_hyp_568 α),
      h_step_hyp_63064 _ kappa10 (by simp) kappa6 α (Q₀ α) (h_log_le_hyp_920 α) (h_log_hyp_568 α),
      h_step_hyp_63064 _ h_mono_hyp_4 (by simp) h_le_hyp_2754 α (Q₀ α) (h_log_le_hyp_920 α) (h_log_hyp_568 α)⟩)
    Q₂ h_le_hyp_13348 h_log_le_hyp_482 (fun α => h_step_hyp_63064 _ h_mono_hyp_8 (by simp) h_step_hyp_61426 α (Q₂ α) (h_lt_hyp_2098 α) (h_log_le_hyp_10 α))
  have h_step_hyp_57390 : MatrixLinearExpansionNs u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_54638 α).toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) = fun α => (h_step_hyp_54638 α).toConvexMeasureNs1988 := funext fun α => (h_step_hyp_42722 α).symm
    have := h_step_hyp_47996 J
    rwa [e] at this
  have h1 := ArtinDedekindLSeries.ConvexMeasureNs1482.MatrixLinearExpansionNs.IsZmodZmodPropPred24 (q' := qx) θ h_step_hyp_57390
  have val_fld_5846 : ∀ i, ∃ ζ' : ZmodLogZmodStruct w sc (q i) ((convexMeasureDef_368 θ K i).convex_measure_eq_lem_2594 h η), ζ'.toConvexMeasureNs1988 = (h_step_hyp_55514 i).toConvexMeasureNs1988 ∧ ConvexMeasureNs1482.AbsZmodStruct2 ζ' :=
    fun i => convex_measure_eq_lem_288 (convex_measure_eq_lem_2746 K θ h η i).symm (h_step_hyp_55514 i) (h_step_hyp_7920 i)
  have hSR : ∀ i, ∃ ζ' : ZmodLogZmodStruct w sc (qx i) ((P i).convex_measure_eq_lem_2594 h η), ζ'.toConvexMeasureNs1988 = (h_step_hyp_50368 i).toConvexMeasureNs1988 ∧ ConvexMeasureNs1482.AbsZmodStruct2 ζ' :=
    fun i => convex_measure_eq_lem_288 (convex_measure_eq_lem_2942 hKP h η i).symm (h_step_hyp_50368 i) (h_step_hyp_28466 i)
  choose h_step_hyp_2214 h_step_hyp_36570 h_step_hyp_61216 using val_fld_5846
  choose h_step_hyp_34244 h_step_hyp_41764 h_step_hyp_14750 using hSR
  let h_step_hyp_29672 : ∀ s, ZmodLogZmodStruct w sc (Sum.elim q qx s) ((Sum.elim (convexMeasureDef_368 θ K) P s).convex_measure_eq_lem_2594 h η) := fun s =>
    match s with
    | Sum.inl i => h_step_hyp_2214 i
    | Sum.inr i => h_step_hyp_34244 i
  have h_mem_hyp_2630 : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_10488
    linarith
  have h_step_hyp_37330 := ConvexMeasureNs1482.log_prop_of_prod_lem_10 (q' := qx) h_card_lt_hyp θ h_mem_hyp_2630 hs1 hsS h_step_hyp_59286 hRS hR' h_mem_hyp_3828 log_height_finrank_le_lem_62
  have h3 := zmod_eq_lem_254 (Q := Sum.elim q qx) (fun s => (h_step_hyp_29672 s).toConvexMeasureNs1988)
  have eL : (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_29672 (Sum.inl i)).toConvexMeasureNs1988 : ConvexMeasureNs1988 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_55514 i).toConvexMeasureNs1988 : ConvexMeasureNs1988 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg ConvexMeasureNs1988.coreArithmeticDef_34 (funext fun i => h_step_hyp_36570 i)
  have coreArithmeticDef_1016 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_29672 (Sum.inr i)).toConvexMeasureNs1988 : ConvexMeasureNs1988 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_50368 i).toConvexMeasureNs1988 : ConvexMeasureNs1988 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg ConvexMeasureNs1988.coreArithmeticDef_34 (funext fun i => h_step_hyp_41764 i)
  refine ⟨⟨h_step_hyp_29672, fun s => ?_, ConvexMeasureNs1482.IsZmodZmodPropPred10 θ qx u, convex_measure_prop_lem_496 _ h_step_hyp_37330, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact h_step_hyp_61216 i
    | inr i => exact h_step_hyp_14750 i
  · have a1 := MatrixLinearExpansionNs.tensorLiouvilleDef_10 (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := MatrixLinearExpansionNs.tensorLiouvilleDef_10 (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h_eq_hyp_4572 X hX
    have a3 := h3 X hX
    rw [eL, coreArithmeticDef_1016] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact sqrt_le_lem_84 (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986
