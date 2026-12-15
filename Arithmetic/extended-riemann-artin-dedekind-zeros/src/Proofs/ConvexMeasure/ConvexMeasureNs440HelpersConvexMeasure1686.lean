module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.CoreArithmetic.CoreArithmeticNs130ExpLeLog
public import Proofs.ConvexMeasure.FullConvexMeasureLe
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.FullConvexMeasure1686
public import Proofs.ConvexMeasure.ConvexMeasureNs476ConvexMeasureMem
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.ConvexMeasure.ConvexMeasureBoxNs4BoxConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.CoreArithmetic.CoreArithmeticNs1222CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.CoreArithmeticNs130

section Helpers

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_prop_lem_1686 {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem convex_measure_prop_lem_680 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e) (he : e ≤ e') :
    MatrixLinearExpansionNs y y' e' := fun X hX => (h X hX).trans he

private theorem convex_measure_prop_lem_1044 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem convex_measure_eq_lem_4140 {g : CoreArithmeticNs2422} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.absDef_114 i) (h' : μ ∈ g.absDef_114 i') : i = i' := by
  unfold CoreArithmeticNs2422.absDef_114 at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_eq_hyp_8490, h2'⟩ := h'
  by_contra coeff_ne_zero_of_val_lem
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.val_fld_5168.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.val_fld_6058.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem convex_measure_exists_lem_226 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : Full.IsSumLtPred18 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold Full.IsSumLtPred18
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ coeff_ne_zero_of_val_lem
      have hn : μ ∉ g.absDef_114 i := fun h => coeff_ne_zero_of_val_lem (convex_measure_eq_lem_4140 h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold Full.IsSumLtPred18
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem convex_measure_prop_lem_914 (g : CoreArithmeticNs2422) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    ConvexMeasureNs1910 n (Full.IsSumLtPred18 g f) := by
  refine ⟨fun j => ?_, ⟨1, convex_measure_exists_lem_226 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Full.IsSumLtPred18
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.absDef_114 i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold Full.IsSumLtPred18
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold Full.IsSumLtPred18
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem convex_measure_le_lem_3356 {h : ℝ} (hh : 0 < h) : ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold coreArithmeticDef_2856
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem convex_measure_lt_lem_228 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (i₀ val_fld_1420 i : ℕ)
    (hi : i ∈ IsLogLePred60 η i₀ val_fld_1420) :
    i < (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).K ∧
      (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).absDef_114 i ⊆ Set.Icc (3 * ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ)) (4 * ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ)) := by
  simp only [IsLogLePred60, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold CoreArithmeticNs130.IsExpLePred24 at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold CoreArithmeticNs2422.absDef_114 at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * Real.exp (i * (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * Real.exp ((i + 1) * (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [convex_measure_le_lem_3356 hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have sqrtNormIntegralDef := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem convex_measure_exists_lem_222 (v : ArtinDedekindLSeries.ConvexMeasureNs188.Node2) : Full.zmodAbsDef 0 v = 0 := by
  cases v <;> simp [Full.zmodAbsDef]

private theorem convex_measure_eq_lem_6802 {sc : CoreArithmeticNs3364} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.ConvexMeasureNs1206 sc Q a) : ∃ J' : w.ConvexMeasureNs1206 sc Q b, J'.toArtinGaloisNs814.toConvexMeasureNs1988 = J.toArtinGaloisNs814.toConvexMeasureNs1988 := by
  subst hab
  exact ⟨J, rfl⟩

private theorem convex_measure_eq_lem_7240 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : CoreArithmeticNs118 f) (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) :
    MatrixLinearExpansionNs (card_prop_lem_8 θ (tensorLiouvilleDef_10 f hf (ConvexMeasureNs1988.coreArithmeticDef_34 F))) (tensorLiouvilleDef_10 f hf (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => card_prop_lem_8 θ (F α))) 0 := by
  intro X hX
  have hU := convex_measure_eq_lem_5558 hf X hX
  have key := convex_measure_eq_lem_3404 θ F (fun o => f (X o)) hU
  show dist ((card_prop_lem_8 θ (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y fun o => f (X o)) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => card_prop_lem_8 θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem convex_measure_eq_of_zmod_lem_188 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), ConvexMeasureNs1988 w (ZMod (q α))) :
    MatrixLinearExpansionNs (tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 q))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)) 0 := by
  intro X hX
  have h0 := (MatrixLinearExpansionNs.smul c (Full.ConvexMeasureNs476.convex_measure_eq_of_zmod_lem_132 F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (ConvexMeasureNs1482.ConvexMeasureBoxNs4.convex_measure_eq_lem_336 _ _ c).symm

end Helpers

theorem log_le_lem_1296 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hT : IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.ConvexMeasureNs1206 sc q (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420)
      fun i => if i ∈ IsLogLePred60 η i₀ val_fld_1420 then m else 0),
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (2 ^ e) ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
      MatrixLinearExpansionNs (card_prop_lem_8 (5 * m : ℝ≥0) (convexMeasureDef_876 (coreArithmeticDef_2856 h) (κ * ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : MatrixLinearNs1586 κ m => 2 ^ e) v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : MatrixLinearNs1586 κ m => q) 0 fun α => J₀ α.1)))
        (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) := by
  obtain ⟨c₀, artin_galois_exists_of_submodule_matrix_lem⟩ := Full.mvpolyPolyMvpolyDef hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨MatrixLinearNs730, cf, hM⟩ := artin_galois_exists_of_submodule_matrix_lem ce hce (⌈A⌉₊ + 1)
  refine ⟨MatrixLinearNs730, fun C hC => ?_⟩
  obtain ⟨c', matrix_linear_eq_lem_5466⟩ := CoreArithmeticNs130.log_le_lem_786 c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS i₀ hi₀ hi₀' e q _ he1 matrix_linear_eq_lem_6442 hq hlq J₀ J
  have h_step_hyp_39990 : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have h_le_hyp_15420 : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_step_hyp_61688 : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_step_hyp_17040 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
  have h_eq_hyp_7168 : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hS.prop_fld_1952
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.prop_fld_194; omega) hS.prime_val_lt_lem_2.inj_le_lem_42
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨schemes_curves_mem_lem_272, artin_galois_eq_lem_782, hnm, hq', h_le_hyp_1090, h_le_hyp_7598, h_le_hyp_4002, hCf⟩ := CoreArithmeticNs1222.core_arithmetic_le_of_log_lem_10 hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, schemes_curves_mem_lem_272⟩⟩
  have h_log_le_hyp_64 : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) h_step_hyp_17040
    linarith
  obtain ⟨h_step_hyp_6722, h_eq_hyp_6304, h_mem_hyp_2032⟩ := matrix_linear_eq_lem_5466 ce B x sc h η Θ hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420
    (CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx h_step_hyp_39990 hS.prime_val_lt_lem_2) hce hS.polynomial_rings_exists_lem_300 hS.core_arithmetic_le_lem_686 (h_eq_hyp_7168 c' h_step_hyp_39990) hS.prop_fld_134 h_log_le_hyp_64 hS.log_eq_fld_2
  have h_le_hyp_2972 : 1 ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_6304.2.2.1
  have h_le_hyp_5008 : 1 ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_eq_hyp_7034 : ArtinGaloisNs1314 cf sc (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) sc.T := AnalyticZeroFree.ArtinGaloisNs1314.convex_measure_prop_lem_1146 h_eq_hyp_6304 val_fld_5822 (le_max_right _ _)
  have h_le_hyp_9662 : ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ h_le_hyp_5008 (le_max_right C cf)).trans h_mem_hyp_2032
  have h_le_hyp_8320 : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 h_le_hyp_15420).trans hS.prime_val_lt_lem_2.prop_fld_1084
  have h_ne_zero_hyp_1696 : 0 < (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β := (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).val_fld_5168
  have h_step_hyp_57952 : (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have h_log_hyp_580 : Real.log ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos h_ne_zero_hyp_1696 (by linarith)) (mul_le_mul_of_nonneg_right h_step_hyp_57952 (by linarith))).trans hS.log_le_fld_6
  have h_le_hyp_14012 : (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.val_fld_128]
  have h_step_hyp_17658 : ⌈(MatrixLinearNs730 : ℝ) * Real.log Θ / (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (MatrixLinearNs730 : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) h_step_hyp_17040) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).η⌉₊ ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + val_fld_1420
    rw [hS.log_eq_fld_2]
  have h_eq_hyp_3824 : ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ) = 2 / 5 * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * Real.exp (i₀ * (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [convex_measure_le_lem_3356 hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_le_hyp_1264 : ((⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast schemes_curves_mem_lem_272)) h_le_hyp_4002
  have h_log_eq_hyp_6 : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have norm_le_lem_540 : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have h_step_hyp_49332 : (MatrixLinearNs730 : ℝ) ^ m * sc.Y ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf MatrixLinearNs730 cf (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β hC h_le_hyp_15420 h_ne_zero_hyp_1696 h_step_hyp_57952
  have hJt : ∀ α : MatrixLinearNs1586 κ m, ∃ val_fld_1388 : w.ConvexMeasureNs1206 sc (2 ^ e) (Full.IsSumLtPred8 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) (IsLogLePred60 η i₀ val_fld_1420) m α.2),
      val_fld_1388.toArtinGaloisNs814.toConvexMeasureNs1988 = (J α).toArtinGaloisNs814.toConvexMeasureNs1988 := fun α =>
    convex_measure_eq_lem_6802 (core_arithmetic_eq_of_log_lem_4 hS.hh hS.hη hS.val_fld_128 hS.m_pos i₀ val_fld_1420 hS.log_eq_fld_2 α.2) (J α)
  choose J' hJ' using hJt
  have sumDef_264 : ∀ φ : Fin κ, MatrixLinearExpansionNs (card_prop_lem_8 (5 * m : ℝ≥0)
      (Full.zmodDef_10 m 0 (J₀ φ) (2 ^ e) (coreArithmeticDef_2856 h) ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊))
      (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (m + 1) => (J (φ, β.2)).toArtinGaloisNs814.toConvexMeasureNs1988))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) h_step_hyp_6722 h_eq_hyp_7034 h_le_hyp_9662 hS.polynomial_rings_exists_lem_300 h_le_hyp_8320 hS.prime_val_lt_lem_2.polynomial_rings_iff_lem_178 Θ m hS.m_pos hS.combinatorics_graph_le_lem_680 hS.prop_fld_2256 hS.core_arithmetic_le_lem_686
      (h_eq_hyp_7168 cf h_le_hyp_15420) hS.log_le_fld_36 h_log_hyp_580 h_le_hyp_14012 (coreArithmeticDef_2856 h) i₀ h_step_hyp_17658 hK h_eq_hyp_3824 (IsLogLePred60 η i₀ val_fld_1420) m le_rfl hS.combinatorics_graph_le_lem_680
      (fun i hi => convex_measure_lt_lem_228 hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420 i hi) ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) h_le_hyp_1264
      q (2 ^ e) ⟨e, rfl⟩ norm_le_lem_540 h_log_eq_hyp_6 h_step_hyp_49332 (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have h_mem_hyp_2336 := (Full.convex_measure_prop_of_log_card_lem_14 (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) fun i => if i ∈ IsLogLePred60 η i₀ val_fld_1420 then m else 0) hS.polynomial_rings_exists_lem_300
    (fun _ => convex_measure_prop_lem_914 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) fun i => by split_ifs <;> [exact hS.combinatorics_graph_le_lem_680; exact Nat.zero_le _])
    (fun _ => convex_measure_exists_lem_226 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) h_log_eq_hyp_6
    (by push_cast; exact hq') (ϖ := coreArithmeticDef_2856 h) h_le_hyp_1090 h_le_hyp_7598 (R' := ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [convex_measure_exists_lem_222] at h_mem_hyp_2336
  have h2 := MatrixLinearExpansionNs.card_prop_lem_8 (5 * m : ℝ≥0) h_mem_hyp_2336
  have h3 := convex_measure_eq_lem_7240 (5 * m : ℝ≥0) (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => Full.zmodDef_10 m 0 (J₀ φ) (2 ^ e) (coreArithmeticDef_2856 h) ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := MatrixLinearExpansionNs.tensorLiouvilleDef_10 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (MatrixLinearExpansionNs.coreArithmeticDef_34 sumDef_264)
  have h5 := convex_measure_eq_of_zmod_lem_188 (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
  refine convex_measure_prop_lem_680 (convex_measure_prop_lem_1686 (convex_measure_prop_lem_1686 (convex_measure_prop_lem_1686 h2 h3) h4) h5) ?_
  show ConvexMeasureNs1482.tendstoDef sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_hyp_6660 _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_le_hyp_6660, Real.rpow_neg_one, div_eq_mul_inv]
  have h_le_hyp_11138 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.core_arithmetic_le_lem_686
  have h_step_hyp_21172 : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le h_le_hyp_6660.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold ConvexMeasureNs1482.tendstoDef
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have h_le_hyp_13446 : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast h_step_hyp_61688
    have h_lt_hyp_1412 : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos h_le_hyp_6660 _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos h_lt_hyp_1412 _) (Real.rpow_le_rpow h_lt_hyp_1412.le hS.prop_fld_1952 (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le, Real.rpow_neg h_le_hyp_6660.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast schemes_curves_mem_lem_272)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left h_step_hyp_21172 hs1
  have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left h_le_hyp_11138 (Real.sqrt_nonneg (κ : ℝ))
  have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_left hss hy0.le
  have core_arithmetic_iff_lem_736 : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have matrix_linear_eq_lem_10522 : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end ArtinDedekindLSeries.Base.ConvexMeasureNs440
