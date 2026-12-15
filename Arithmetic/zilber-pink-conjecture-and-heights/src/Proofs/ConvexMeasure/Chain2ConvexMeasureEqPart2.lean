module
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdeal
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_zero_lem_510 (a : ℕ) : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ 0 a 0 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by linarith [hs.t]) (by simp), ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (hs.convex_measure_lt_lem_126 a).le fun p E hE => ?_⟩
  have red : A.primeDef_126 p.1 0 = 0 := convex_measure_iff_lem_82.1 ((convex_measure_eq_lem_1674 p.1 0).2.trans convex_measure_iff_lem_362)
  beta_reduce
  rw [red, (𝒮 p).T.convex_measure_eq_zero_lem_32 E hE.1, ConvexMeasureIncNs.convex_measure_eq_zero_lem_332, dist_self]
  exact (hs.convex_measure_lt_lem_126 a).le
include h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_262 {j a c : ℕ} (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ j a c)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ 𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s,
    ∃ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 d 𝒮 B G ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) (s.lam ^ c) := by
  filter_upwards [h,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_174 n h₀] with s h h_eq_hyp_5914 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (h_eq_hyp_5914 (ex n j) 0 (convex_measure_le_lem_2222 n j)) (abs_zmod_le_lem_14 _)
  obtain ⟨I, hI⟩ := convex_measure_exists_lem_76 hG.fin
  obtain ⟨l, hl⟩ := convex_measure_exists_lem_64 (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) (insert (val_iff_lem_8 (s.matrix_linear_le_lem_4 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := polynomial_rings_exists_lem_66 (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2682
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) → norm_integral_eq_of_measurable_lem G ≤ 2 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_40 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.prime_le_lem n,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_312 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := ConvexMeasureNs2124.core_arithmetic_eventually_of_abs_lem lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := combinatorics_graph_le_lem_1850 (A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))
  rw [(convex_measure_eq_lem_1674 p.1 G).2, (ConvexMeasureIncNs.convex_measure_eq_zero_lem_978 _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_534 (k c : ℕ) (hk : 2 ≤ k)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 36 * k + 183 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) (h_le_hyp_2460 : c + 1 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (coeff_exists_lem_24 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s q → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (coeff_exists_lem_24 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (absDef_484 B.X w) ≤ s.convexMeasureDef_126 2 ∧
      norm_integral_eq_of_measurable_lem w ≤ 3 * norm_integral_eq_of_measurable_lem z + s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 5 + 20 ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p =>
        let e := 3 * dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) + 20
        let u := IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B (coeff_exists_lem_24 p)
        dist (B.g 6 • A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e ∧ norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ e ∧ norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e) := by
  obtain ⟨C₁, h_step_hyp_24334, hQ⟩ := Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_24 (n := n) hA h₀ k (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    hQ,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hs hQ matrix_eq_zero_lem_168 𝒮 q q' B z R coeff_exists_lem_24 hq hq' sq sq' hz hR fix
  clear h_le_hyp_4588 h_le_hyp_2460 h_step_hyp_24334
  unfold Arithmetic2.ConvexMeasureBoxNs.ConvexMeasurePermNs at sq sq'
  have ht := hs.convex_measure_le_lem_750
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem, h_step_hyp_16176, red⟩ := hQ 𝒮 B z R _ coeff_exists_lem_24 hq hq' (by linarith [sq_nonneg (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)]) hz
    (by linarith [hs.convex_measure_le_lem_26 k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, sum_ne_zero_of_abs_lem.trans (hs.convex_measure_le_lem_3056 hk), h_step_hyp_16176.trans ?_, red.mono (hs.convex_measure_le_lem_3056 (by omega)) fun _ h => h⟩
  · linarith [hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem hk, hs.convex_measure_le_lem_26 k]
  · linarith [hs.convex_measure_le_lem_766 (show c < c + C₁ + 1 by omega), hs.convex_measure_le_lem_766 (show C₁ < c + C₁ + 1 by omega),
      hs.convex_measure_le_lem_26 (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.tendsto_eventually_lem_46]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.mvpoly_poly_eq_lem (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : 3 * a' + 9 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 d 𝒮 B G ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) (s.lam ^ c) →
    ∃ y, Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a') ∧ norm_integral_eq_of_measurable_lem y ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * s.lam)) := by
  obtain ⟨a₁, h_step_hyp_24334, hloc⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4100 n h₀ (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨C₁, h_step_hyp_6592, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem hA h₀ 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_3382, hQ⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_534 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    hloc,
    prod_prop_lem,
    hQ,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1438 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_40 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2682 (A := A) (n := n) h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (a₁ + a' + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 1 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))]
    with s hs hloc prod_prop_lem hQ small hat h_step_hyp_16176 matrix_eq_zero_lem_168 one convexMeasureDef_126 𝒮 j hj B G hG
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592 h_step_hyp_3382
  set ε := (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a₁ + a' + 2)
  have hl := hs.tendsto_eventually_lem_46
  have ht := hs.t
  have hlt : 100 * (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by nlinarith [hs.convex_measure_le_lem_3398]
  have val_fld_1682 : 100 * s.lam ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by nlinarith
  have hq := s.convex_measure_le_lem_1610 n C₀ (ex n j + 1)
  have h_eq_hyp_7112 := hG.rat.smul hA s.idealNormIdealDiscrDef_2
  rw [hs.idealNormIdealDiscrDef_2, ← pow_succ'] at h_eq_hyp_7112
  obtain ⟨z, hz, h_step_hyp_18898, h_step_hyp_1490⟩ := prod_prop_lem B.X _ _ _ (convex_measure_eq_lem_2088 hq _) (small _ (combinatorics_graph_le_lem_722 n j)) h_eq_hyp_7112
    (by linarith [hs.convex_measure_le_lem_4136]) (by linarith)
  have h_lt_hyp_322 := h_step_hyp_16176 𝒮 j hj.le _ _ _ G (convex_measure_le_lem_2222 n j) (by linarith [hs.convex_measure_le_lem_4186 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [convex_measure_eq_lem_6884, hs.idealNormIdealDiscrDef_2] at h_step_hyp_18898
  choose coeff_exists_lem_24 fix sum_ne_zero_of_abs_lem sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, prop_fld_452, h_step_hyp_33700, h_step_hyp_34414⟩ := hQ 𝒮 B z _ coeff_exists_lem_24 hq (s.convex_measure_le_lem_1610 n C₀ _) (small _ (combinatorics_graph_le_lem_722 n j))
    (small _ ((Nat.le_succ _).trans (combinatorics_graph_le_lem_722 n j)))
    (hz.mono le_rfl (hs.convex_measure_le_lem_3190 (by omega) (by omega)))
    (by linarith [hs.convex_measure_le_lem_4136, hs.matrix_linear_mem_of_mvpoly_poly_lem_134]) fix
  refine ⟨y, ⟨hy, prop_fld_452, ((h_step_hyp_1490.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 h_step_hyp_34414).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.matrix_linear_mem_of_mvpoly_poly_lem_134]⟩
  · linarith [hs.convex_measure_le_lem_452 a', hs.convex_measure_le_lem_3740 (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.convex_measure_lt_lem_126 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.val_fld_2586 (convex_measure_le_lem_2222 n j) p
  have hz₀ : dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := sum_ne_zero_of_abs_lem p E hE
    rw [← (𝒮 p).prime_iff_lem_38, convex_measure_eq_lem_5090, ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566,
      ConvexMeasureIncNs.convex_measure_iff_lem_276 _ (convex_measure_eq_lem_2088 hq _).1, dist_comm] at h₁
    have h₂ := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • G)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X) (s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))
      (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X)
    rw [dist_self, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.idealNormIdealDiscrDef_2, ← MatrixLinearNs110.convex_measure_eq_lem_6320] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.primeDef_126 p.1 z) (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • G) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X)
      (s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p))]
  have h_lt_hyp_2144 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_lt_hyp_194 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_eq_hyp_9484 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') hl.le
  have range : ConvexMeasureExactNs y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h_coeff_eq_hyp_48, hrange, h_step_hyp_47996⟩ := convex_measure_exists_of_prime_lem_2 (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h_coeff_eq_hyp_48.mono (by linarith), hrange, by linarith⟩
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
