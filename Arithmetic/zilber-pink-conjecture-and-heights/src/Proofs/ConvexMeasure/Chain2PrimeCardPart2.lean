module
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart28
public import Proofs.ConvexMeasure.Chain2PrimeCardPart4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.primeCardDef {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : 7 * a' + 17 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = c + 192 ∧ (Arithmetic2.ConvexMeasureBoxNs.CoreArithmeticNs6 d n C₀ j a c → Arithmetic2.ConvexMeasureBoxNs.CoreArithmeticNs128 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, h_step_hyp_24334, h_step_hyp_6592, hloc⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem_8 n h₀ (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨C', h_step_hyp_3382, h_step_hyp_35970⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem_10 (n := n) hA h₀ r 3 c (by omega) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    h,
    hloc,
    h_step_hyp_35970,
    Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_eq_of_prime_lem_4 (n := n) hA h₀ 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.zmod_lt_lem_32 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1438 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 C' (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (a₁ + a' + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 3 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hs h hloc h_step_hyp_35970 hcop hper small matrix_eq_zero_lem_168 one convexMeasureDef_126 𝒮
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592 h_step_hyp_3382
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := convex_measure_eq_lem_6072 shadow
  have hl := hs.tendsto_eventually_lem_46
  obtain ⟨l', ne⟩ := convex_measure_exists_lem_464 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) (val_iff_lem_8 (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := polynomial_rings_exists_lem_66 (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _) ne
  have hXY := B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _)
  obtain ⟨hX, hY, ind⟩ := convex_measure_iff_lem_102.1 hXY
  have hW : MatrixLinearNs1134 (mvpolyPolyDef_12 B.X (core_arithmetic_iff_lem_206 B.Y)) :=
    zmod_eq_lem_600 hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, h_step_hyp_15890⟩ := h_step_hyp_35970 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (combinatorics_graph_le_lem_722 n j)) hy
  have core_arithmetic_eq_of_prime_lem_4 := hcop 𝒮 w _ _ (fun p => absDef_484 B.Y ((Arithmetic2.ConvexMeasureBoxNs.rho s) r • yo p B.X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W (mvpolyPolyDef_12 B.X (core_arithmetic_iff_lem_206 B.Y)))) hw le_rfl
    (by linarith [hs.log_eventually_lem_26])
  refine ⟨B.val_fld_2586, w, hw, ((shadow.core_arithmetic_eq_lem_264 h_step_hyp_15890).core_arithmetic_eq_lem_264 core_arithmetic_eq_of_prime_lem_4).mono ?_ ?_⟩
  · linarith [hs.convex_measure_le_lem_452 a', hs.convex_measure_le_lem_3740 (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.convex_measure_lt_lem_126 (a' + 1),
      hs.convex_measure_le_lem_3056 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, convex_measure_exists_lem_240, sum_ne_zero_of_abs_lem⟩, hp₁⟩, hp₂⟩
  have weight : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo p B.X)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a₁ + a' + 2) * s.lam := by
    rw [← hs.convex_measure_le_lem_1402 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (pow_pos hs.convex_measure_le_lem_750 r).le
  have h_le_hyp_9328 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_3740 (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have h_lt_hyp_2144 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_lt_hyp_194 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_eq_hyp_9484 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh convex_measure_exists_lem_240).mono (by linarith)) hXY (by linarith [hs.convex_measure_le_lem_3678 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [ConvexMeasureIncNs.prime_iff_lem_38]
  exact hyh E hE
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.card_prod_ne_zero_lem {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : 5 * a' + 17 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = c + 380 ∧ (Arithmetic2.ConvexMeasureBoxNs.CoreArithmeticNs128 d n C₀ j a c → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ j a c → Arithmetic2.ConvexMeasureBoxNs.WittSubspaceNs66 d n C₀ j a' C')) := by
  obtain ⟨a₁, h_step_hyp_24334, hloc⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3466 n h₀ (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨C₁, h_step_hyp_6592, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 hA h₀ 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_3382, hQ⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_534 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    h,
    h',
    hloc,
    prod_prop_lem,
    hQ,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1438 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_174 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_40 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_198 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (a₁ + a' + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 1 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))]
    with s hs h h' hloc prod_prop_lem hQ small submoduleDef_50 hat base matrix_eq_zero_lem_168 one convexMeasureDef_126 𝒮
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592 h_step_hyp_3382
  set δ := (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := convex_measure_eq_lem_6072 shadow
  have hl := hs.tendsto_eventually_lem_46
  have hq := s.convex_measure_le_lem_1610 n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := convex_measure_exists_lem_464 (s.matrix_linear_le_lem_4 n C₀ 1) (val_iff_lem_8 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := polynomial_rings_exists_lem_66 hq (s.convex_measure_le_lem_1610 n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (core_arithmetic_iff_lem_206 B.Y) (submoduleDef_50 1 B.val_fld_2586 le_rfl)
    fun ω => (abs_zmod_le_lem_14 _ ω).trans (by exact_mod_cast convex_measure_eventually_lem_94 base (convex_measure_le_lem_2222 n j))
  have h_eq_hyp_7112 := hG.smul hA s.idealNormIdealDiscrDef_2
  rw [hs.idealNormIdealDiscrDef_2, ← pow_succ'] at h_eq_hyp_7112
  have range : 4 * (s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by gcongr; linarith [hs.convex_measure_le_lem_3398, hs.t]
    linarith [hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem (show 2 ≤ 4 by omega), hs.convex_measure_le_lem_26 2]
  have hc := hs.artin_galois_le_of_nat_deg_lem (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, h_step_hyp_1490⟩ := prod_prop_lem y _ _ _ _ _ hy h_eq_hyp_7112 le_rfl (by linarith [hs.convex_measure_le_lem_26 4])
    (by linarith [hs.convex_measure_le_lem_2644]) (by linarith [hs.convex_measure_le_lem_2644])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.convex_measure_le_lem_766 (show c + 1 < c + C₁ + 2 by omega), hs.convex_measure_le_lem_766 (show C₁ < c + C₁ + 2 by omega),
      hs.convex_measure_le_lem_26 (c + C₁ + 2)]
  have h_exists_hyp_318 : ∀ p, ∃ coeff_exists_lem_24 : (𝒮 p).W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) coeff_exists_lem_24 ∧ (CoreArithmeticNs2922 (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) →
        dist coeff_exists_lem_24 (yh p E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a₁ * s.lam → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B coeff_exists_lem_24)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a₁ * s.lam →
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B coeff_exists_lem_24))) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a₁ * s.lam → ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) →
        dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B coeff_exists_lem_24)) ((𝒮 p).T.q j E) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 1) * s.lam)) := fun p => by
    by_cases mid : CoreArithmeticNs2922 (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, zmod_eventually_lem_12 _, fun h => absurd h mid⟩
  choose coeff_exists_lem_24 fix h_coeff_ne_hyp using h_exists_hyp_318
  obtain ⟨w, hw, -, -, h_step_hyp_15890⟩ := hQ 𝒮 B z _ coeff_exists_lem_24 hq (s.convex_measure_le_lem_1610 n C₀ _) (small _ (combinatorics_graph_le_lem_722 n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.convex_measure_le_lem_766 (show 4 < 5 by omega), hs.convex_measure_le_lem_26 4]) fix
  refine ⟨B.val_fld_4726, w, hw, ConvexMeasureNs2124.mono (((shadow.core_arithmetic_eq_lem_264 lift).core_arithmetic_eq_lem_264 h_step_hyp_1490).core_arithmetic_eq_lem_264 h_step_hyp_15890) ?_ ?_⟩
  · linarith [hs.convex_measure_le_lem_452 a', hs.convex_measure_le_lem_3740 (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.convex_measure_lt_lem_126 (a' + 1),
      hs.convex_measure_le_lem_3056 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, sum_ne_zero_of_abs_lem⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := h_coeff_ne_hyp p mid
  obtain ⟨E₁, h_step_hyp_23638⟩ := hat _ B.val_fld_4726 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, h_step_hyp_29610⟩ := hat 1 B.val_fld_2586 le_rfl p
  have hz₀ : dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ h_step_hyp_23638 h_step_hyp_29610
    rw [← (𝒮 p).prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, dist_comm] at h₁
    have h₂ := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 y) (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • G)) ((𝒮 p).convexMeasureDef_4 (yh p E₁))
      (s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E₂))
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.idealNormIdealDiscrDef_2, ← MatrixLinearNs110.convex_measure_eq_lem_6320] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ h_step_hyp_29610) hl.le
    linarith [sum_ne_zero_of_abs_lem E₁ h_step_hyp_23638, hs.convex_measure_le_lem_3678 4, dist_triangle4 (A.primeDef_126 p.1 z) (A.primeDef_126 p.1 y ⊞₂ A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • G))
      ((𝒮 p).convexMeasureDef_4 (yh p E₁) ⊞₂ s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E₂)) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p))]
  have h_lt_hyp_2144 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_lt_hyp_194 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_eq_hyp_9484 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.convex_measure_eq_lem_1760 (abs_zmod_le_lem_4 (convex_measure_eq_lem_2088 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.prop_fld_360 j hj).eqv _ _ hE.1, ← (𝒮 p).prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_lem_6066] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_exists_lem_60 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : 2 * a' + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = c + 258 ∧ (Arithmetic2.ConvexMeasureBoxNs.WittSubspaceNs66 d n C₀ j a c → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, h_step_hyp_24334, hloc⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem_6 n h₀ (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨C', h_step_hyp_6592, h_step_hyp_35970⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_eventually_lem_10 (n := n) hA h₀ r 5 c (by omega) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328,
    h,
    hloc,
    h_step_hyp_35970,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_458 (n := n) hA h₀ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1438 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.prime_le_lem n,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 2 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hs h hloc h_step_hyp_35970 h_step_hyp_26082 small hG one convexMeasureDef_126 𝒮 V submoduleDef_50 hV
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.tendsto_eventually_lem_46
  have hq := s.convex_measure_le_lem_1610 n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := submoduleDef_50.1
  obtain ⟨g, l', core_arithmetic_eq_lem_5888, move⟩ := convex_measure_exists_lem_20 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.prop_fld_360 j hj).eqv) (abs_zmod_le_lem_4 (convex_measure_eq_lem_2088 hq l).1) g
  rw [show convex_measure_eq_lem_1760 g (core_arithmetic_iff_lem_206 (artinGaloisDef_50 _ l)) = core_arithmetic_iff_lem_206 (artinGaloisDef_50 _ l') from congrArg core_arithmetic_iff_lem_206 move] at lift'
  have hX := convex_measure_eq_lem_2088 hq l'
  have ind := convex_measure_prop_of_disjoint_lem_2 (zmod_le_lem_72 _ l') hI (Finset.disjoint_singleton_left.2 core_arithmetic_eq_lem_5888)
  choose E₀ h_step_hyp_40588 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind submoduleDef_50 hV
  obtain ⟨w, hw, h_step_hyp_15890⟩ := h_step_hyp_35970 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) submoduleDef_50.1 (zmod_eq_lem_600 hX ind) (small _ (combinatorics_graph_le_lem_722 n _))
    (hy.g hA g)
  have h_log_ne_zero_hyp : s.idealNormIdealDiscrDef_2 ≠ 0 := fun e => hl.ne' (by rw [← hs.idealNormIdealDiscrDef_2, e, NNReal.coe_zero])
  have core_arithmetic_eq_lem_3856 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (2 * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 1)) (5 * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 1)) (s.idealNormIdealDiscrDef_2⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine ConvexMeasureNs2124.mono (ConvexMeasureNs2124.core_arithmetic_eq_lem_264 lift' h_step_hyp_15890) (by linarith [hs.convex_measure_le_lem_3740 (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * dist (A.primeDef_126 p.1 (g • y)) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.q j (E₀ p))) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 1) * s.lam := by
      rw [← hs.convex_measure_le_lem_1402 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (h_step_hyp_40588 p)) (pow_pos hs.convex_measure_le_lem_750 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := CoreArithmeticNs3666.convex_measure_eq_zero_lem s.idealNormIdealDiscrDef_2 (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2⁻¹ • w)) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G (j + 1) E))
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, smul_smul, mul_inv_cancel₀ h_log_ne_zero_hyp, one_smul, hs.idealNormIdealDiscrDef_2, ← MatrixLinearNs110.convex_measure_eq_lem_6320] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have polynomial_rings_exists_lem_300 := hs.convex_measure_le_lem_4186 a'.succ_pos
  obtain ⟨G, h_step_hyp_47376, matrixDef_102⟩ := h_step_hyp_26082 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.prop_fld_1926 _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.convex_measure_le_lem_3974 _ hj).coreArithmeticDef_824 E hE).integrable_integral_eq_of_tendsto_lem⟩) submoduleDef_50 (by linarith) (by linarith)
    (hw.smul hA s.idealNormIdealDiscrDef_2⁻¹) core_arithmetic_eq_lem_3856
  refine ⟨G, h_step_hyp_47376.mono le_rfl ?_, matrixDef_102.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.idealNormIdealDiscrDef_2]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.matrix_linear_le_lem_14)
  all_goals linarith [hs.convex_measure_le_lem_452 a', hs.convex_measure_lt_lem_126 (a' + 1), hs.convex_measure_le_lem_2670 1]
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
