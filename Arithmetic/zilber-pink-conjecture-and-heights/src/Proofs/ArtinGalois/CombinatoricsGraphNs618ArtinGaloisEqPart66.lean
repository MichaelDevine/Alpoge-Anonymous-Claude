module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart93
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart46
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois3058
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe1548
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart16
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart34
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart11
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1280
open PlacedTensorLiouville AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_of_inj_lem_36 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (artinGaloisDef_1122 p j α : ArtinGaloisStruct538 κ Ps n) := by
  intro a b h
  simp only [artinGaloisDef_1122] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem artin_galois_ne_lem_70 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (artinGaloisDef_1122 p n a : ArtinGaloisStruct538 κ Ps n) ≠ artinGaloisDef_1122 p (2 * n + 1) b := by
  simp only [artinGaloisDef_1122, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem artin_galois_eq_lem_4138 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) (a : κ) :
    (artinGaloisDef_1122 p (2 * n + 1) a : ArtinGaloisStruct538 κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [artinGaloisDef_1122, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem artin_galois_eq_lem_3068 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (artinGaloisDef_1122 p n a : ArtinGaloisStruct538 κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [artinGaloisDef_1122, if_neg (show n ≠ 0 by omega)]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1280

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_le_lem_1006 (hH : IsExpGaloisExistsPred L) : ∃ h_le_hyp_2566 : ℕ, 10 ≤ h_le_hyp_2566 ∧ ∀ c₂ : ℕ, h_le_hyp_2566 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
      (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)
          ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p (fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := artin_galois_le_lem_1242 hH
  obtain ⟨a₂, ha₂, h₂⟩ := artin_galois_le_lem_314 hH
  obtain ⟨a₃, ha₃, h₃⟩ := core_arithmetic_exists_of_log_surj_lem hH
  obtain ⟨a₄, h₄⟩ := sum_le_lem_1548 hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have h_step_hyp_48100 : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := artin_galois_le_lem_3356 (L := L) c₂ cF
  obtain ⟨b₃, h_ideal_exists_hyp⟩ := artin_galois_le_lem_3142 (L := L) c₂ cF h_step_hyp_48100
  obtain ⟨b₄, h_ne_zero_hyp_388⟩ := artin_galois_le_lem_2208 (L := L) c₂ cF h_step_hyp_48100
  obtain ⟨h_le_hyp_11920, h_eq_hyp_7132⟩ := artin_galois_le_lem_90 (L := L) c₂ cF h_step_hyp_48100
  obtain ⟨b₆, h_eq_hyp_7738⟩ := artin_galois_le_lem_2542 (L := L) c₂ cF
  obtain ⟨h_le_hyp_15390, h_eq_hyp_4768⟩ := ArtinGaloisNs1348.core_arithmetic_le_lem_4212 (L := L) c₂ cF h_step_hyp_48100
  obtain ⟨b₈, h_eq_hyp_9462⟩ := ArtinGaloisNs2242.core_arithmetic_le_lem_5614 (L := L) c₂ cF h_step_hyp_48100
  refine ⟨b₁ + b₂ + b₃ + b₄ + h_le_hyp_11920 + b₆ + h_le_hyp_15390 + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.prop_fld_1292
  have hn : 1 ≤ sc.n := sc.core_arithmetic_le_lem_838
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → ArtinGaloisStruct538 κ Ps sc.n := fun α => artinGaloisDef_1122 P sc.n α with hpos
  set scheme_eq_lem_284 : κ → ArtinGaloisStruct538 κ Ps sc.n := fun α => artinGaloisDef_1122 P (2 * sc.n + 1) α with hft
  have h_step_hyp_43802 : Function.Injective pos := ArtinGaloisNs1280.artin_galois_eq_of_inj_lem_36 P sc.n
  have h_finite_hyp_50 : Function.Injective scheme_eq_lem_284 := ArtinGaloisNs1280.artin_galois_eq_of_inj_lem_36 P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ scheme_eq_lem_284 b := fun a b => ArtinGaloisNs1280.artin_galois_ne_lem_70 hn P a b
  have core_arithmetic_le_lem_6836 : ∀ a, U.lv.Λ.part (scheme_eq_lem_284 a) = 0 := fun a => by
    rw [show scheme_eq_lem_284 a = _ from ArtinGaloisNs1280.artin_galois_eq_lem_4138 P a]
    exact U.lv.artin_galois_le_lem_314 P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := K.prop_fld_1224
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_55652 : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.exp_eventually_lem_18.1.2.2.2.1
  have h_ne_zero_hyp_1696 : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < artinGaloisDef_1158 g sc.T := by
    unfold artinGaloisDef_1158
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ artinGaloisDef_310 p := (p.1.P).2.two_le
  have h_eq_hyp_9192 := core_arithmetic_le_lem_6390 hP2 hx
  have h_le_hyp_12266 : 0 < coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) := by
    have : (0 : ℝ) < coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) := by linarith [h_eq_hyp_9192.1]
    exact_mod_cast this
  set s₀ := coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n with hs₀
  set ω := IsCoreArithmeticLePred362 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n with hω
  have hPs : artinGaloisDef_310 p ∣ s₀ := by
    simp only [hs₀, coreArithmeticDef_696]
    exact dvd_pow h_eq_hyp_9192.2.2 (by omega)
  have h_step_hyp_52650 : s₀ ∣ ω := by
    simp only [hs₀, hω, IsCoreArithmeticLePred362]
    exact dvd_mul_right _ _
  have h_step_hyp_2520 : ω ≠ 0 := by
    simp only [hω, IsCoreArithmeticLePred362, coreArithmeticDef_696]
    positivity
  haveI : NeZero ω := ⟨h_step_hyp_2520⟩
  obtain ⟨W, hW⟩ := ArtinGaloisNs1666.disjoint_exists_lem_62 U ω
  have h_le_hyp_10292 : MatrixLinearNs1134 (fun o γ => U.lv.prop_fld_274 γ o) := ArtinGaloisNs1666.artin_galois_prop_lem_1932 U
  have core_arithmetic_mem_lem_832 := h_ne_zero_hyp_388 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U
  have hnr := h_eq_hyp_7132 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U
  have h_step_hyp_47986 : ∀ α, K.IsLogCardNeZeroPred2 (absDef_88 (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have h_step_hyp_32248 : ∀ α, K.IsLogCardNeZeroPred2 (absDef_88 (Ps := Ps) g sc.T sc.n q (scheme_eq_lem_284 α)) := fun α => (hF α).2.2.2.2.2.1
  have h_step_hyp_59220 : ∀ α, K.SchemesCurvesNs40 (absDef_88 (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      ArtinGaloisNs1280.artin_galois_eq_lem_3068 hn P α
    rw [e]
    exact h_eq_hyp_7738 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (h_ideal_exists_hyp c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ K (ArtinGaloisStruct538 κ Ps sc.n)
    (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.prop_fld_76 p hp)
    core_arithmetic_mem_lem_832 U.lv.prop_fld_274 h_le_hyp_10292 hnr pos scheme_eq_lem_284 h_step_hyp_43802 h_finite_hyp_50 hdisj core_arithmetic_le_lem_6836 s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    h_step_hyp_47986 h_step_hyp_32248 (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW h_step_hyp_52650 hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set val_fld_2002 : ℝ≥0 := Finset.univ.sup s' with h_le_hyp_2948
  set t : κ → ℝ≥0 := fun α => s' α / val_fld_2002 with ht'
  have hle : ∀ α, s' α ≤ val_fld_2002 := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = val_fld_2002 • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : val_fld_2002 = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have h_le_hyp_7004 : (val_fld_2002 : ℝ) ≤ g.β * sc.T := by
    have h : val_fld_2002 ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => absDef_88 (Ps := Ps) g sc.T sc.n q (pos α)) (K.artin_galois_prop_lem_2710 h_step_hyp_47986)
    fun α => U.lv.prop_fld_274 (pos α)) with hu
  set h_eq_hyp_7248 : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) with h_step_hyp_55278
  have h_le_hyp_13574 : 0 ≤ h_eq_hyp_7248 := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have h_eq_hyp_32 : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) := dist_nonneg
    positivity
  have hchain : tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) u ≤
      tensorLiouvilleDef_126 u (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w U.lv.prop_fld_274 pos W))) + h_eq_hyp_7248 := by
    have := e1; have := e2; simp only [h_step_hyp_55278]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (K.iA α) (artinGaloisDef_1616 p)) -
    U.sc₂.T ^ (-4 : ℤ)) with h_mem_hyp_920
  have h_eq_hyp_98 : MatrixLinearNs1134 (fun o α => U.lv.prop_fld_274 (pos α) o) := ArtinGaloisNs1666.artin_galois_prop_of_inj_lem_2 U h_step_hyp_43802
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ K
    (fun α => absDef_88 (Ps := Ps) g sc.T sc.n q (pos α)) (K.artin_galois_prop_lem_2710 h_step_hyp_47986) h_step_hyp_59220
    (fun α => U.lv.prop_fld_274 (pos α)) h_eq_hyp_98 t ht
  have matrix_linear_eq_lem_9940 := h₃ c₂ (by omega) cF hcF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ K (ArtinGaloisStruct538 κ Ps sc.n)
    (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.prop_fld_76 p hp)
    core_arithmetic_mem_lem_832 U.lv.prop_fld_274 h_le_hyp_10292 hnr pos h_step_hyp_43802 (K.artin_galois_prop_lem_2710 h_step_hyp_47986) ω W hW (hPs.trans h_step_hyp_52650) hom u (Or.inr rfl) t ht h_eq_hyp_7248 υ
    h_le_hyp_13574 hchain hM
  have hR := ArtinGaloisNs416.log_card_le_lem_156 p
  have h_sum_hyp_8 := h_eq_hyp_4768 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U p hp
  rw [← h_step_hyp_55278] at h_sum_hyp_8
  have polynomial_rings_eq_lem_5442 := h_eq_hyp_9462 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U (val_fld_2002 : ℝ) (NNReal.coe_nonneg val_fld_2002) h_le_hyp_7004
  have h_sum_hyp_258 : ∀ α, Real.log (artinGaloisDef_1616 p) - 3 * g.η ≤
      IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (K.iA α) (artinGaloisDef_1616 p)) := fun α =>
    (log_exp_ne_zero_lem_4 (coreArithmeticDef_1476 g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) (artinGaloisDef_440 w p U.lv.prop_fld_274 pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [h_mem_hyp_920, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (h_sum_hyp_258 α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := ArtinGaloisNs1740.artin_galois_le_lem_1910 w p (fun α => U.lv.prop_fld_274 (pos α)) h_eq_hyp_98 (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) s' t val_fld_2002 hst
  have h_eq_hyp_1790 : (val_fld_2002 : ℝ) * ∑ α, (t α : ℝ) * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ val_fld_2002 := NNReal.coe_nonneg val_fld_2002
  calc _ ≤ (val_fld_2002 : ℝ) * tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) (artinGaloisDef_440 w p U.lv.prop_fld_274 pos t) +
          2 * norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274).matrix_linear_eq_lem_3254 := hB
    _ ≤ (val_fld_2002 : ℝ) * (∑ α, (t α : ℝ) * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274).matrix_linear_eq_lem_3254 := by gcongr
    _ = ∑ α, s α p * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) +
          ((val_fld_2002 : ℝ) * sc.T ^ (-10 : ℤ) + 2 * norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274).matrix_linear_eq_lem_3254) := by
      rw [mul_add, h_eq_hyp_1790]; ring
    _ ≤ _ := by linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
