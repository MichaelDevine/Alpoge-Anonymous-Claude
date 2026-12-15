module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part3
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section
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
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.rho (r : ℕ) : ((Arithmetic2.ConvexMeasureBoxNs.rho s) r : ℝ) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r := Real.coe_toNNReal _ (pow_pos h.convex_measure_le_lem_750 r).le
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_2342 : 0 < (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ∧ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 := ⟨h.convex_measure_lt_lem_126 2, h.convex_measure_le_lem_3740 (Nat.zero_le 2)⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_2288 : (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.convex_measure_le_lem_2342
  have := h.tendsto_eventually_lem_46
  rw [convexMeasureDef_912, polynomial_rings_prop_lem_12, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.core_arithmetic_le_lem_3084 : absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := by
  obtain ⟨h₀, h₁⟩ := h.convex_measure_le_lem_2342
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end ConvexMeasureConeNs24
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1438 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k ≤ 2 * n + 51, Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s (s.matrix_linear_le_lem_4 n C₀ k) :=
  Arithmetic2.ConvexMeasureBoxNs.log_le_lem_1560 n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_174 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k l, 1 ≤ k →
    ArtinGaloisNs1154 s n C₀ (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.zmod_le_lem_88 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_198 n (C₀ := C₀) (by omega)] with s h_eq_hyp_5914 hb k l hk
  refine h_eq_hyp_5914 _ _ (le_trans ?_ (convex_measure_eventually_lem_94 hb hk)) (convex_measure_eq_lem_2088 (s.convex_measure_le_lem_1610 n C₀ k) l)
  simp [Sc.matrix_linear_le_lem_4]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_40 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k l, 1 ≤ k → ∀ p : PolynomialRingsNs922 C₀ s.J,
    ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_174 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_54] with s h_eq_hyp_5914 hat k l hk using hat (h_eq_hyp_5914 k l hk)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.prime_le_lem (n : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p}
    (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)), ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 n 0 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _), (T.prop_fld_1926 j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ j * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 2 := mul_le_mul_of_nonneg_left hs.core_arithmetic_le_lem_3084 (Nat.cast_nonneg _)
    _ ≤ n * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 1 := mul_le_mul hj' (hs.convex_measure_le_lem_3740 one_le_two) (hs.convex_measure_lt_lem_126 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504] using hn
section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
variable [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] [SMulCommClass convexMeasureDef_312 ℝ≥0 X]
end Cone
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 10 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {q : ℕ} [NeZero q] (W : towerBound → ZMod q) (u : A.M.F) (R D : ℝ),
    MatrixLinearNs1134 W → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 + 1) (D + s.lam ^ C') ∧ norm_integral_eq_of_measurable_lem v ≤ norm_integral_eq_of_measurable_lem u + s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 20 + 2 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 u ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, h_step_hyp_24334, hF⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_56 hA 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_6592, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 hA h₀ (c + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    hF,
    prod_prop_lem,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (C₁ + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hs hF prod_prop_lem matrix_eq_zero_lem_168 q _ W u R D hW hq hu hR hD
  clear h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  have hH : 400 * H W ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_step_hyp_17488, h_eventually_hyp_20⟩ := hF W hW.1 (by linarith [log_le_lem_1278 W])
  have h_eq_hyp_8118 := h_step_hyp_17488.smul hA s.idealNormIdealDiscrDef_2
  rw [hs.idealNormIdealDiscrDef_2, ← pow_succ'] at h_eq_hyp_8118
  have hl := hs.tendsto_eventually_lem_46
  have ht := hs.convex_measure_le_lem_750
  obtain ⟨v, core_arithmetic_eq_lem_15176, sum_ne_zero_of_abs_lem, red⟩ := prod_prop_lem u _ _ _ _ _ hu h_eq_hyp_8118 (hR.trans (hs.artin_galois_le_of_nat_deg_lem (by omega)))
    (by linarith [hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem (show 2 ≤ c + 2 by omega), show 0 < s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 by positivity])
    (hD.trans (hs.convex_measure_le_lem_2644)) (by linarith [hs.convex_measure_le_lem_2644])
  refine ⟨v, core_arithmetic_eq_lem_15176.mono le_rfl ?_, ?_, red.mono (hs.convex_measure_le_lem_3056 (by omega)) fun p hp => ?_⟩
  · linarith [hs.convex_measure_le_lem_3190 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_le_hyp_1532 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [convex_measure_eq_lem_5852 hW.1]; linarith) (by positivity) |>.2
    have h_step_hyp_21598 : norm_integral_eq_of_measurable_lem (s.idealNormIdealDiscrDef_2 • F) ≤ s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 20 + s.convexMeasureDef_126 1) := by
      rw [convex_measure_eq_lem_6884, hs.idealNormIdealDiscrDef_2]
      gcongr
      linarith [combinatorics_graph_le_lem_1850 F (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W)]
    linarith [combinatorics_graph_le_lem_1850 v (u ⊞₂ s.idealNormIdealDiscrDef_2 • F), convex_measure_le_lem_1508 u (s.idealNormIdealDiscrDef_2 • F), hs.convex_measure_le_lem_3678 (c + 2), hs.convex_measure_eq_lem_3304]
  · have h_step_hyp_26672 : dist (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • F)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ≤ 1 := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.idealNormIdealDiscrDef_2, ← convex_measure_eq_lem_3152 p.1 hW.1, ← hs.convex_measure_eq_lem_3304]
      gcongr
      exact (convex_measure_le_lem_2554 p.1 _ _).trans h_eventually_hyp_20
    have := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 u) (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • F)) (A.primeDef_126 p.1 u) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 u ⊞₂ A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • F))
      (A.primeDef_126 p.1 u ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W), hs.convex_measure_le_lem_3678 (c + 2)]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem_10 (r k c : ℕ) (hk : 1 ≤ k)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : r + 1 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) (h_le_hyp_4588 : 30 * k + 79 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) (h_le_hyp_2460 : c + 3 * k + 17 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {Γ : Type} (Z : towerBound → Γ)
    {q : ℕ} [NeZero q] (W : towerBound → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → MatrixLinearNs1134 W → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 1) fun p =>
      dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 Z ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • yo p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W W))) ≤
        (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo p)) + 3) := by
  obtain ⟨C₁, h_step_hyp_24334, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem hA h₀ (k + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_6592, h_step_hyp_27034⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) hA h₀ (k + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    prod_prop_lem,
    h_step_hyp_27034,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 4 r (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (c + C₁ + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))]
    with s hs prod_prop_lem h_step_hyp_27034 hr matrix_eq_zero_lem_168 𝒮 Γ Z q _ W y yo IsConvexMeasureExistsPred82 hW hq hy
  clear h_le_hyp_2918 h_le_hyp_4588 h_le_hyp_2460 h_step_hyp_24334 h_step_hyp_6592
  have h_mem_hyp_240 := hy.smul hA ((Arithmetic2.ConvexMeasureBoxNs.rho s) r)
  rw [hs.rho] at h_mem_hyp_240
  have weight : ∀ m, 4 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.tendsto_eventually_lem_46 m).le
  have hrange : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * s.lam ^ k + s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem (show 2 ≤ k + 1 by omega), hs.convex_measure_le_lem_766 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have h_eq_hyp_7622 : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.artin_galois_le_of_nat_deg_lem (show c + 1 ≤ c + C₁ + 1 by omega), hs.convex_measure_le_lem_766 (show C₁ < c + C₁ + 1 by omega),
      hs.convex_measure_le_lem_26 (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.artin_galois_le_of_nat_deg_lem (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := mul_pos hs.tendsto_eventually_lem_46 (pow_pos hs.convex_measure_le_lem_750 2)
  obtain ⟨v, core_arithmetic_eq_lem_15176, -, h_step_hyp_30550⟩ := prod_prop_lem W _ _ _ hW hq h_mem_hyp_240 (by linarith) (by linarith [hs.convex_measure_le_lem_26 C₁])
  obtain ⟨w, hw, -, h_step_hyp_15890⟩ := h_step_hyp_27034 𝒮 Z v _ _ (fun p => (Arithmetic2.ConvexMeasureBoxNs.rho s) r • yo p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W W) IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176 (by linarith)
    (by linarith [hs.log_eventually_lem_26])
  refine ⟨w, hw.mono hrange ?_, (h_step_hyp_30550.core_arithmetic_eq_lem_264 h_step_hyp_15890).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left h_eq_hyp_7622 _).trans (hs.convex_measure_le_lem_3190 (by omega) (by omega))
  · linarith [hs.convex_measure_le_lem_3056 (show 1 ≤ k + 1 by omega)]
  · have := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • y)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • (𝒮 p).convexMeasureDef_4 (yo p))
      (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)
    rw [dist_self, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.rho, ← MatrixLinearNs110.convex_measure_eq_lem_6320] at this
    have h_eq_hyp_534 : (𝒮 p).convexMeasureDef_4 ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • yo p ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W W) =
        (Arithmetic2.ConvexMeasureBoxNs.rho s) r • (𝒮 p).convexMeasureDef_4 (yo p) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W := by
      rw [ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_iff_lem_276 _ hW.1]
    have h₂ := hp.2
    rw [h_eq_hyp_534] at h₂
    linarith [hp.1, hs.convex_measure_le_lem_3678 (k + 1), dist_triangle (A.primeDef_126 p.1 v)
      (A.primeDef_126 p.1 ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • y) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W) ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • (𝒮 p).convexMeasureDef_4 (yo p) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) W)]
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
