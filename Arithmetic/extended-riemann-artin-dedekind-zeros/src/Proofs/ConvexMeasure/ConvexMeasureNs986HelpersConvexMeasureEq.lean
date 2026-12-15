module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs986AbsZmodZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs1202CoreArithmeticEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146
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

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_eq_lem_3602 (K : σ → AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (convexMeasureDef_368 θ K α).convex_measure_eq_lem_2594 h η = fun m μ => min (convexMeasureDef_770 h η K α m μ) θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_368, convexMeasureDef_770]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem core_arithmetic_eq_lem_24866 {K P : σ → AbelianHeightsNs136} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).convex_measure_eq_lem_2594 h η = fun m μ => convexMeasureDef_770 h η K α m μ - θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_770]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_prop_lem_1824 {K : σ → AbelianHeightsNs136} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).ConvexMeasureSitesNs2 m k₀ k₁) (α : σ) :
    (convexMeasureDef_368 θ K α).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [convexMeasureDef_368]
    exact min_le_min_right θ (ha k hij)
  · simp only [convexMeasureDef_368]
    exact (min_le_left _ _).trans (hle j k)
  · simp [convexMeasureDef_368, hz j k hj]
  · refine hs j k fun h0 => coeff_ne_zero_of_val_lem ?_
    simp [convexMeasureDef_368, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_exists_of_log_lem {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have val_fld_2864 : 0 < T := by linarith
  have h_norm_hyp_30 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_ne_zero_hyp_2010 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log val_fld_2864]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have val_fld_2826 : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have val_fld_1674 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_le_hyp_3908 : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have h_le_hyp_13636 : lo ≤ L := le_max_left _ _
  have h_le_hyp_4022 : 0 ≤ L := le_trans (by linarith) h_le_hyp_3908
  have h_exp_le_hyp_80 : 1 ≤ Real.exp L := Real.one_le_exp h_le_hyp_4022
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [h_mem_hyp_3974 α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log polynomial_rings_eq_lem_1442, h_ne_zero_hyp_2010]
      _ ≤ Real.exp L := Real.exp_le_exp.2 h_le_hyp_3908
      _ ≤ _ := val_fld_2826
  · calc lo ≤ L := h_le_hyp_13636
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) val_fld_2826
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) val_fld_2826) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem convex_measure_eq_lem_7400 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.ConvexMeasureNs1206 sc Q a) : (hab ▸ J : w.ConvexMeasureNs1206 sc Q b).toArtinGaloisNs814.toConvexMeasureNs1988 = J.toArtinGaloisNs814.toConvexMeasureNs1988 := by
  subst hab
  rfl

private def convexMeasureDef_256 (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem convex_measure_prop_of_zmod_lem_44 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, ConvexMeasureNs1988 w (ZMod (Q s))) (hN : ∀ s (X : towerBound → ZMod (Q s)), MatrixLinearNs1134 X → ConvexMeasureConeNs14 ((F s).Y X))
    {y : ConvexMeasureNs1988 w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 F) y δ) :
    Le (IsAbsZmodZmodEqPred4 (Q := fun i => Q (Sum.inr i)) (P := P)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i)) y δ := by
  classical
  have h_bij_hyp_4 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => IsAbsZmodZmodEqPred4 (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [IsAbsZmodZmodEqPred4] at this
      exact add_right_cancel this
    · funext i
      simp [IsAbsZmodZmodEqPred4]
  have h_step_hyp_27808 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (IsAbsZmodZmodEqPred4 (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have h_bij_hyp_6 : ∀ d, Function.Bijective fun a => act' a d := fun d => (h_bij_hyp_4 d).prodMap (h_step_hyp_27808 d)
  have hcomm : ∀ a d, convexMeasureDef_256 Q (act' a d) = IsZmodZmodEqPred20 (convexMeasureDef_256 Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := ConvexMeasureNs194.convex_measure_prop_of_bij_lem_8 h (MatrixLinearNs370.convex_measure_eq_lem_4216 (convexMeasureDef_256 Q)) h_bij_hyp_6 hcomm
  have h3 := convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := IsAbsZmodZmodEqPred4 (Q := fun i => Q (Sum.inr i)) (P := P)) h_bij_hyp_4 (fun _ _ => rfl) h2
  have h4 : MatrixLinearExpansionNs (push (tensorLiouvilleDef_10 (convexMeasureDef_256 Q) (MatrixLinearNs370.convex_measure_eq_lem_4216 (convexMeasureDef_256 Q)) (ConvexMeasureNs1988.coreArithmeticDef_34 F)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, h_mem_hyp_3324⟩ := sum_eq_zero_of_submodule_card_lem (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A U) := convex_measure_iff_lem_102.2 ⟨hA, hU, h_mem_hyp_3324.symm⟩
    rw [matrix_linear_eq_lem_12342 _ A U hAU]
    have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => convexMeasureDef_256 Q (mvpoly_poly_eq_lem_28 A U o) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hAU (convexMeasureDef_256 Q)
    have hZ' := (convex_measure_iff_lem_316 (E := fun s o => convexMeasureDef_256 Q (mvpoly_poly_eq_lem_28 A U o) s)).1 IsConvexMeasureExistsPred82
    obtain ⟨K, hK, hmem, hKN⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hZ'.2
      (x := fun s => (F s).Y fun o => convexMeasureDef_256 Q (mvpoly_poly_eq_lem_28 A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := convex_measure_eq_lem_4132 hK hmem
    have hL : (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)).Y U ∈ K := convex_measure_mem_lem_126 hK _ fun i => hmem (Sum.inl i)
    have h_step_hyp_11654 := (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)).fix U hU
    have h_step_hyp_17556 := (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i)).fix A hA
    have hY : (tensorLiouvilleDef_10 (convexMeasureDef_256 Q) (MatrixLinearNs370.convex_measure_eq_lem_4216 (convexMeasureDef_256 Q)) (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y (mvpoly_poly_eq_lem_28 A U) =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)).Y U ⊞₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, convex_measure_eq_lem_982 h_mem_hyp_3324 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 A) (hKN _ hL) h_step_hyp_11654 h_step_hyp_17556, ConvexMeasureNs1308.convex_measure_eq_lem_4636 h_step_hyp_17556,
      dist_self]
  simpa using convex_measure_prop_lem_472 h3 h4

end Helpers

theorem log_zmod_le_lem_2 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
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
    WittSubspaceNs42 u R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₁ α) (convexMeasureDef_770 h η P' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ MatrixLinearNs1250 / 10 ^ 9 →
    (∀ (PolynomialRingsNs2192 : σ → ℕ) [∀ i, NeZero (PolynomialRingsNs2192 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ PolynomialRingsNs2192 i) →
        (∀ i, lo ≤ Real.log (PolynomialRingsNs2192 i) ∧ Real.log (PolynomialRingsNs2192 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.ConvexMeasureNs1206 sc (PolynomialRingsNs2192 i) (convexMeasureDef_770 h η P i),
          Le IsAbsZmodZmodEqPred4 (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1482.IsZmodZmodPropPred10 θ qx u)
            ((δ + ConvexMeasureNs1482.tendstoDef sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s θ u
    hT _ hSup hK _ hP h_step_hyp_27948 h_le_hyp_10488 hKP _ hcard hUT hlo _ matrix_linear_eq_lem_13028 h_mem_hyp_3974 deriv_card_coeff_prop_lem h_ideal_hyp_46 _ h_step_hyp_25224 _ h_le_hyp_5302 _ _ _ _ h_step_hyp_46372 _ _ _ _ _ _ _ _ _ _ PolynomialRingsNs2192 _ h_coeff_mem_hyp_6
    h_step_hyp_20796 J
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ val_fld_5822
  have h_step_hyp_48878 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [h_ideal_hyp_46 α]
  have hp : ∀ α m μ, convexMeasureDef_770 h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (convexMeasureDef_770 h η K α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => min (convexMeasureDef_770 h η K α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => convexMeasureDef_770 h η K α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) ((1 / 2 : ℝ≥0) • convexMeasureDef_770 h η K α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) ((1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η K α + fun m μ => min (convexMeasureDef_770 h η K α m μ) θ))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) ((1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η K α + fun m μ => convexMeasureDef_770 h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← convex_measure_eq_lem_3602 K θ h η α]
      exact (hSup _ (convex_measure_prop_lem_1824 hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← core_arithmetic_eq_lem_24866 hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [convexMeasureDef_770]
      rw [← CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_23444]
      exact (hSup _ (CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_21402 (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [convexMeasureDef_770]
      rw [← CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_19174]
      exact (hSup _ (CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (hK α) (CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [convexMeasureDef_770]
      rw [← CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_10536]
      exact (hSup _ (CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (hK α) (CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (qx α) (fun m μ => convexMeasureDef_770 h η K α m μ - θ), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α
    rw [← core_arithmetic_eq_lem_24866 hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have h_eq_hyp_4680 : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (deriv_coeff_nat_deg_le_lem_6 c)
        _ ≤ q₁' α := h_le_hyp_5302 α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (deriv_coeff_nat_deg_le_lem_6 10)
        _ ≤ qx α := h_step_hyp_25224 α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (deriv_coeff_nat_deg_le_lem_6 10)
        _ ≤ q α := h_ideal_hyp_46 α
    have l1 := Real.log_le_log hq3 h_eq_hyp_4680
    have sqrtNormIntegralDef := Real.log_le_log (hq3.trans_le h_eq_hyp_4680) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((deriv_card_coeff_prop_lem α).trans l1) (by linarith [h_mem_hyp_3974 α])
  have hA := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_18 hT hσ hUT h_le_hyp_10488 h_step_hyp_27948 hp h_step_hyp_48878 h_mem_hyp_3974 u hex hcell h_step_hyp_46372
  obtain ⟨QL, h_step_hyp_60204, h_eq_hyp_9128⟩ := convex_measure_exists_of_log_lem h_ne_zero_hyp_2010 hlo h_mem_hyp_3974
  have h_eq_hyp_6548 := hex QL (fun i => (h_eq_hyp_9128 i).1) (fun i => ⟨(h_eq_hyp_9128 i).2.1, by linarith [(h_eq_hyp_9128 i).2.2]⟩)
  have hPe : ∀ i, convexMeasureDef_770 h η P i = fun m μ => convexMeasureDef_770 h η K i m μ - θ := fun i => core_arithmetic_eq_lem_24866 hKP h η i
  let h_step_hyp_16160 : ∀ i, w.ConvexMeasureNs1206 sc (PolynomialRingsNs2192 i) (fun m μ => convexMeasureDef_770 h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.ConvexMeasureNs1206 sc (Sum.elim QL PolynomialRingsNs2192 s) (Sum.elim (fun α m μ => min (convexMeasureDef_770 h η K α m μ) θ)
      (fun α m μ => convexMeasureDef_770 h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (h_eq_hyp_6548 i).2.1.some
    | Sum.inr i => h_step_hyp_16160 i
  have h1 := hA (Sum.elim QL PolynomialRingsNs2192)
    (fun s => match s with
      | Sum.inl i => (h_eq_hyp_9128 i).1
      | Sum.inr i => h_coeff_mem_hyp_6 i)
    (fun s => match s with
      | Sum.inl i => (h_eq_hyp_9128 i).2
      | Sum.inr i => h_step_hyp_20796 i) J'
  have hN : ∀ s (X : towerBound → ZMod (Sum.elim QL PolynomialRingsNs2192 s)), MatrixLinearNs1134 X → ConvexMeasureConeNs14 ((J' s).toArtinGaloisNs814.toConvexMeasureNs1988.Y X) := by
    intro s X hX
    exact convex_measure_eq_lem_3976 ((J' s).toArtinGaloisNs814.toConvexMeasureNs1988.mean X hX)
  have h2 := convex_measure_prop_of_zmod_lem_44 (fun s => (J' s).toArtinGaloisNs814.toConvexMeasureNs1988) hN h1
  have sumDef_588 : (fun i => (J' (Sum.inr i)).toArtinGaloisNs814.toConvexMeasureNs1988) = fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988 :=
    funext fun i => convex_measure_eq_lem_7400 (hPe i) (J i)
  rw [sumDef_588] at h2
  refine polynomial_rings_prop_lem_1776 h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have complex_analytic_lt_lem_12 : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986
