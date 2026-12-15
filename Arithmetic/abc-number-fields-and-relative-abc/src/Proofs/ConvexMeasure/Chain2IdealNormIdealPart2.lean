import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472
import Proofs.ConvexMeasure.Chain2ConvexMeasureCone
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part5
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
namespace ConvexMeasureConeNs24
variable {s : Sc} (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 s)
include h
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.idealNormIdealDiscrDef_2 : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ h.tendsto_eventually_lem_46.le
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_2342 : 0 < (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ∧ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 :=
  ⟨h.convex_measure_lt_lem_126 2, h.convex_measure_le_lem_3740 (Nat.zero_le 2)⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.core_arithmetic_le_lem_3084 : absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := by
  obtain ⟨h₀, h₁⟩ := h.convex_measure_le_lem_2342
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end ConvexMeasureConeNs24
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_174 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k l, 1 ≤ k →
    ArtinGaloisNs1154 s n C₀ (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.zmod_le_lem_88 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_198 n (C₀ := C₀) (by omega)] with s h_eq_hyp_5914 hb k l hk
  refine h_eq_hyp_5914 _ _ (le_trans ?_ (convex_measure_eventually_lem_94 hb hk)) (convex_measure_eq_lem_2088 (s.convex_measure_le_lem_1610 n C₀ k) l)
  simp [Sc.matrix_linear_le_lem_4]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.prime_le_lem (n : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8,
        ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p}
    (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)), ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 n 0 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _), (T.prop_fld_1926 j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ j * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 2 :=
        mul_le_mul_of_nonneg_left hs.core_arithmetic_le_lem_3084 (Nat.cast_nonneg _)
    _ ≤ n * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 1 := mul_le_mul hj' (hs.convex_measure_le_lem_3740 one_le_two) (hs.convex_measure_lt_lem_126 _).le
        (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504] using hn
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 10 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧
        (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {q : ℕ} [NeZero q] (W : towerBound → ZMod q) (u : A.M.F) (R D : ℝ),
    MatrixLinearNs1134 W → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 + 1) (D + s.lam ^ C') ∧ norm_integral_eq_of_measurable_lem v ≤
        norm_integral_eq_of_measurable_lem u + s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 20 + 2 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J =>
          dist (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 u ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, h_step_hyp_24334, hF⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_56 hA 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_6592, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 hA h₀ (c + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    hF,
    prod_prop_lem,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (C₁ + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))
        (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hs hF prod_prop_lem matrix_eq_zero_lem_168 q _ W u R D hW hq hu hR hD
  clear h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  have hH : 400 * H W ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_step_hyp_17488, h_eventually_hyp_20⟩ := hF W hW.1 (by linarith [log_le_lem_1278 W])
  have h_eq_hyp_8118 := h_step_hyp_17488.smul hA s.idealNormIdealDiscrDef_2
  rw [hs.idealNormIdealDiscrDef_2, ← pow_succ'] at h_eq_hyp_8118
  have hl := hs.tendsto_eventually_lem_46
  have ht := hs.convex_measure_le_lem_750
  obtain ⟨v, core_arithmetic_eq_lem_15176, sum_ne_zero_of_abs_lem, red⟩ := prod_prop_lem u _ _ _ _ _ hu h_eq_hyp_8118 (hR.trans (hs.artin_galois_le_of_nat_deg_lem (by omega)))
    (by linarith [hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem (show 2 ≤ c + 2 by omega),
          show 0 < s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 by positivity])
    (hD.trans (hs.convex_measure_le_lem_2644)) (by linarith [hs.convex_measure_le_lem_2644])
  refine ⟨v, core_arithmetic_eq_lem_15176.mono le_rfl ?_, ?_, red.mono (hs.convex_measure_le_lem_3056 (by omega)) fun p hp => ?_⟩
  · linarith [hs.convex_measure_le_lem_3190 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_le_hyp_1532 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [convex_measure_eq_lem_5852 hW.1]; linarith) (by positivity) |>.2
    have h_step_hyp_21598 : norm_integral_eq_of_measurable_lem (s.idealNormIdealDiscrDef_2 • F) ≤ s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 20 + s.convexMeasureDef_126 1) := by
      rw [convex_measure_eq_lem_6884, hs.idealNormIdealDiscrDef_2]
      gcongr
      linarith [combinatorics_graph_le_lem_1850 F (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W)]
    linarith [combinatorics_graph_le_lem_1850 v (u ⊞₂ s.idealNormIdealDiscrDef_2 • F), convex_measure_le_lem_1508 u (s.idealNormIdealDiscrDef_2 • F), hs.convex_measure_le_lem_3678 (c + 2),
        hs.convex_measure_eq_lem_3304]
  · have h_step_hyp_26672 : dist (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • F)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ≤ 1 := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.idealNormIdealDiscrDef_2, ← convex_measure_eq_lem_3152 p.1 hW.1, ← hs.convex_measure_eq_lem_3304]
      gcongr
      exact (convex_measure_le_lem_2554 p.1 _ _).trans h_eventually_hyp_20
    have := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 u) (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • F)) (A.primeDef_126 p.1 u) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 u ⊞₂ A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • F))
      (A.primeDef_126 p.1 u ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W), hs.convex_measure_le_lem_3678 (c + 2)]
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
