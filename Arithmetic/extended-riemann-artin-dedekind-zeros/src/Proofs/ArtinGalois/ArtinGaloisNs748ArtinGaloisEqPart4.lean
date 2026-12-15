module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.CoreArithmetic.ArtinGaloisNs748ClosedCoreArithmeticLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs3136ArtinGaloisNs976
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

namespace ArtinGaloisNs1298

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_4324 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.convex_measure_eq_lem_2734 g).dist_eq a b

theorem artin_galois_eq_lem_3828 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (a : h.W.M.F) : norm_integral_eq_of_measurable_lem (g • a) = norm_integral_eq_of_measurable_lem a := by
  show dist (g • a) 0 = dist a 0
  rw [← artin_galois_eq_lem_4324 h g a 0]
  congr 1
  exact (h.W.convex_measure_eq_zero_lem_490 g).symm

theorem artin_galois_eq_lem_1684 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (a : h.W.M.F) : (g • a).integrable_integral_eq_of_tendsto_lem = a.integrable_integral_eq_of_tendsto_lem := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816]

theorem artin_galois_eq_lem_7276 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4068, ← ConvexMeasureNs210.convex_measure_eq_lem_14]

theorem artin_galois_eq_lem_5198 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4068, ConvexMeasureNs210.convex_measure_eq_lem_4974]

theorem artin_galois_prop_lem_1576 (h : Ext L) {I : Finset CombinatoricsGraphNs16} {a : h.W.M.F} (ha : ConvexMeasureConeNs26 I a) (c : ℝ≥0) :
    ConvexMeasureConeNs26 I (c • a) := fun g I' hg hd => by
  rw [artin_galois_eq_lem_7276 h g c a, ha g I' hg hd]

theorem artin_galois_prop_lem_2510 (h : Ext L) {I : Finset CombinatoricsGraphNs16} {a b : h.W.M.F} (ha : ConvexMeasureConeNs26 I a) (hb : ConvexMeasureConeNs26 I b) :
    ConvexMeasureConeNs26 I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e1 e2 ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4974, e1, e2]

theorem artin_galois_mem_lem_724 (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I x) →
    ∃ J₀ : Finset CombinatoricsGraphNs16, ∀ x ∈ l, ConvexMeasureConeNs26 J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := artin_galois_mem_lem_724 h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem core_arithmetic_eq_lem_21408 (h : Ext L) : IsCardLePred12 (0 : h.W.M.F) := by
  show (0 : h.W.M.F).integrable_integral_eq_of_tendsto_lem = 0
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : h.W.M.F), FilteredRingGrading.integral_le_lem_12]
  simp

theorem abs_prop_lem_54 {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 (h.core_arithmetic_eq_lem_17920 p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : IsCardLePred12 Y) (h_mem_hyp_3916 : IsCardLePred12 Y₀) (hU₂ : IsCardLePred12 U₂) (hU₀ : IsCardLePred12 U₀) (hW₂ : IsCardLePred12 W₂)
    (hw : IsCardLePred12 w) (h_step_hyp_55956 : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (h_tot_deg_le_hyp_12 : dist (A • W₂) (A • w) ≤ θ)
    (h_step_hyp_54628 : norm_integral_eq_of_measurable_lem W₂ ≤ ρ) (h_le_hyp_2392 : norm_integral_eq_of_measurable_lem Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₂ ⊞₂ W₂))) -
        (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₂))| ≤
      |(h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y₀ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₀ ⊞₂ w))) -
        (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y₀ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans h_le_hyp_2392
  have cs : ∀ a : h.W.M.F, IsCardLePred12 a → IsCardLePred12 (A • a) := fun a ha => by
    have e : a.integrable_integral_eq_of_tendsto_lem = 0 := ha
    show (A • a).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.integral_le_lem_12, e, mul_zero]
  have IsCoreArithmeticLtPred24 : ∀ a b : h.W.M.F, IsCardLePred12 a → IsCardLePred12 b → IsCardLePred12 (a ⊞₂ b) := fun a b ha hb => by
    have e : a.integrable_integral_eq_of_tendsto_lem = 0 := ha
    have e' : b.integrable_integral_eq_of_tendsto_lem = 0 := hb
    show (a ⊞₂ b).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, IsCardLePred12 z → convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n z ∈ absDef_84 (h.core_arithmetic_eq_lem_17920 p) :=
    fun z hz => (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).prop_fld_256 n hn z hz
  have linear_recurrence_eq_lem_486 := cs _ (IsCoreArithmeticLtPred24 _ _ hU₂ hW₂)
  have linear_recurrence_eq_lem_500 := cs _ hU₂
  have k1' := cs _ (IsCoreArithmeticLtPred24 _ _ hU₀ hw)
  have matrix_linear_eq_lem_1882 := cs _ hU₀
  have CoreArithmeticNs3744 := abs_le_lem_1940 (hm _ linear_recurrence_eq_lem_486) (hm _ linear_recurrence_eq_lem_500) hY h_mem_hyp_3916
  have E2 := abs_le_lem_1940 (hm _ linear_recurrence_eq_lem_486) (hm _ k1') h_mem_hyp_3916 (core_arithmetic_eq_lem_21408 h.toExt)
  have PolynomialRingsNs606 := abs_le_lem_1940 (hm _ linear_recurrence_eq_lem_500) (hm _ matrix_linear_eq_lem_1882) h_mem_hyp_3916 (core_arithmetic_eq_lem_21408 h.toExt)
  have MatrixLinearSysNs := core_arithmetic_eq_zero_lem_76 (hm _ linear_recurrence_eq_lem_486)
  have h_eq_hyp_5600 := core_arithmetic_eq_zero_lem_76 (hm _ k1')
  have ArtinGaloisNs2428 := core_arithmetic_eq_zero_lem_76 (hm _ linear_recurrence_eq_lem_500)
  have h_le_hyp_5102 := core_arithmetic_eq_zero_lem_76 (hm _ matrix_linear_eq_lem_1882)
  have polynomial_rings_eq_lem_5398 : dist (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₂ ⊞₂ W₂))) (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₂)) ≤ A * ρ := by
    refine (core_arithmetic_le_lem_3092 hn linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, CoreArithmeticNs3666.convex_measure_le_lem_3588]
    exact mul_le_mul_of_nonneg_left h_step_hyp_54628 (NNReal.coe_nonneg A)
  have h_dvd_hyp_244 : dist (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₂ ⊞₂ W₂))) (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (core_arithmetic_le_lem_3092 hn linear_recurrence_eq_lem_486 k1').trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_lem_5054]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have h_step_hyp_49908 : dist (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₂)) (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₀)) ≤ A * θ := by
    refine (core_arithmetic_le_lem_3092 hn linear_recurrence_eq_lem_500 matrix_linear_eq_lem_1882).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have h_le_hyp_1304 : dist Y₀ 0 ≤ ρ := h_le_hyp_2392
  have PolynomialRingsNs244 := mul_le_mul h_step_hyp_55956 polynomial_rings_eq_lem_5398 dist_nonneg hθ
  have BinaryPolynomial := mul_le_mul h_le_hyp_1304 h_dvd_hyp_244 dist_nonneg hρ
  have MatrixLinearNs1854 := mul_le_mul h_le_hyp_1304 h_step_hyp_49908 dist_nonneg hρ
  have CoreArithmeticNs1878 : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y₀ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₀ ⊞₂ w))) -
    (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y₀ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₀)))
  have L2 := neg_abs_le ((h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y₀ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • (U₀ ⊞₂ w))) -
    (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y₀ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n (A • U₀)))
  rw [abs_le] at CoreArithmeticNs3744 E2 PolynomialRingsNs606 ⊢
  constructor <;>
    linarith [CoreArithmeticNs3744.1, CoreArithmeticNs3744.2, E2.1, E2.2, PolynomialRingsNs606.1, PolynomialRingsNs606.2, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1878, MatrixLinearSysNs, h_eq_hyp_5600, ArtinGaloisNs2428, h_le_hyp_5102, L1, L2]

end ArtinGaloisNs1298

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ConvexMeasureNs30

theorem coreArithmeticDef_1080 (U : ConvexMeasureNs30 h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      ConvexMeasurePermNs h.toExt ρ w → CoreArithmeticNs1634 h.toExt {y, u} {z, w} →
        |U.s.prodDef_4.b y (U.s.prodDef_4.nu_2 (A • (u ⊞₂ w))) - U.s.prodDef_4.b y (U.s.prodDef_4.nu_2 (A • u))| ≤ A * γ := by
  intro y u h_step_hyp_306 z w _ hw hap
  simp only [AbsVariant, Set.mem_setOf_eq] at h_step_hyp_306
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := h_step_hyp_306
  obtain ⟨hw0, h_norm_lt_hyp_30⟩ := hw
  obtain ⟨k, I, J, h_step_hyp_7186, -, hA, hB⟩ := disjoint_exists_lem_62 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_mvpoly_poly_hyp_4, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, h_mem_hyp_2442⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have h_ideal_hyp_148 : ConvexMeasureConeNs26 J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := ArtinGaloisNs1298.artin_galois_mem_lem_724 h.toExt U.s.IsSchemesCurvesNeZeroPred10 fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.log_eventually_lem_8 x hx; ⟨I', hI'⟩
  obtain ⟨σ, h_step_hyp_50652, h_step_hyp_42960, val_fld_1388, h_norm_le_hyp_172, -, h_le_hyp_6006⟩ := artin_galois_prop_of_disjoint_lem_10 U.s J₀ hJ₀ h_step_hyp_7186.symm
  obtain ⟨g₀, hg₀⟩ := (injDef_80 h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have h_mvpoly_poly_eq_hyp_2 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have ideal_norm_ideal_iff_lem : (injDef_80 h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have matrix_linear_eq_lem_2250 : (injDef_80 h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (h_mem_hyp_2442.mono hK1)
  have mvpolyPolyDef_574 : (injDef_80 h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (h_ideal_hyp_148.mono hK2)
  have c1 : (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 = g₀ • (U.val_fld_2370 i).1 := hg₀ _ ((U.abs_eq_zero_fld i).1.mono h_mvpoly_poly_eq_hyp_2)
  have c2 : (injDef_80 h.toExt).φ (U.val_fld_2370 i).2 = g₀ • (U.val_fld_2370 i).2 := hg₀ _ ((U.abs_eq_zero_fld i).2.mono h_mvpoly_poly_eq_hyp_2)
  have h_eq_hyp_218 : (injDef_80 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((injDef_80 h.toExt).φ (k • u) ⊞₂ (injDef_80 h.toExt).φ (k • w)) := by
    rw [hg₀ _ (ArtinGaloisNs1298.artin_galois_prop_lem_1576 h.toExt
      (ArtinGaloisNs1298.artin_galois_prop_lem_2510 h.toExt (h_mem_hyp_2442.mono hK1) (h_ideal_hyp_148.mono hK2)) A), matrix_linear_eq_lem_2250, mvpolyPolyDef_574,
      ArtinGaloisNs1298.artin_galois_eq_lem_5198 h.toExt]
  have h_eq_hyp_1542 : (injDef_80 h.toExt).φ (A • (k • u)) = A • (injDef_80 h.toExt).φ (k • u) := by
    rw [hg₀ _ (ArtinGaloisNs1298.artin_galois_prop_lem_1576 h.toExt (h_mem_hyp_2442.mono hK1) A), matrix_linear_eq_lem_2250, ArtinGaloisNs1298.artin_galois_eq_lem_7276 h.toExt]
  have artinGaloisDef_670 : σ • (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 = (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 := h_step_hyp_42960 _ (U.abs_eq_zero_fld i).1
  have fU : σ • (injDef_80 h.toExt).φ (U.val_fld_2370 i).2 = (injDef_80 h.toExt).φ (U.val_fld_2370 i).2 := h_step_hyp_42960 _ (U.abs_eq_zero_fld i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← ArtinGaloisNs1298.artin_galois_eq_lem_4324 h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have detDef_12 : dist (σ • (injDef_80 h.toExt).φ (k • y)) ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ≤ U.θ := by
    rw [← artinGaloisDef_670, ArtinGaloisNs1298.artin_galois_eq_lem_4324 h.toExt, ideal_norm_ideal_iff_lem, c1, ArtinGaloisNs1298.artin_galois_eq_lem_4324 h.toExt, h_mvpoly_poly_hyp_4]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.val_fld_2370 i).1
    have matrix_linear_le_lem_2088 : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.sum_ne_zero_of_abs_lem i).1, dist_comm (U.val_fld_2370 i).1 (ℓ i).1]
  have matrix_linear_eq_lem_1834 : dist (σ • (injDef_80 h.toExt).φ (k • u)) ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) ≤ U.θ := by
    rw [← fU, ArtinGaloisNs1298.artin_galois_eq_lem_4324 h.toExt, matrix_linear_eq_lem_2250, c2, ArtinGaloisNs1298.artin_galois_eq_lem_4324 h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.val_fld_2370 i).2
    have matrix_linear_le_lem_2088 : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.sum_ne_zero_of_abs_lem i).2, dist_comm (U.val_fld_2370 i).2 (ℓ i).2]
  have sumDef_106 : IsCardLePred12 (σ • (injDef_80 h.toExt).φ (k • y)) := by
    show (σ • (injDef_80 h.toExt).φ (k • y)).integrable_integral_eq_of_tendsto_lem = 0
    rw [ideal_norm_ideal_iff_lem, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt]
    exact hy0
  have mU : IsCardLePred12 (σ • (injDef_80 h.toExt).φ (k • u)) := by
    show (σ • (injDef_80 h.toExt).φ (k • u)).integrable_integral_eq_of_tendsto_lem = 0
    rw [matrix_linear_eq_lem_2250, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt]
    exact hu0
  have coreArithmeticDef_1512 : IsCardLePred12 (σ • (injDef_80 h.toExt).φ (k • w)) := by
    show (σ • (injDef_80 h.toExt).φ (k • w)).integrable_integral_eq_of_tendsto_lem = 0
    rw [mvpolyPolyDef_574, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_1684 h.toExt]
    exact hw0
  have h_step_hyp_54628 : norm_integral_eq_of_measurable_lem (σ • (injDef_80 h.toExt).φ (k • w)) = norm_integral_eq_of_measurable_lem w := by
    rw [mvpolyPolyDef_574, ArtinGaloisNs1298.artin_galois_eq_lem_3828 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_3828 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_3828 h.toExt]
  have h_le_hyp_2392 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ≤ ρ := by
    rw [c1, ArtinGaloisNs1298.artin_galois_eq_lem_3828 h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.ideal_prime_card_le_lem_2
  have h_ne_zero_hyp_1368 : A ≠ 0 := fun h0 => by
    have := U.ideal_prime_card_le_lem_2
    rw [h0] at this
    exact absurd this (by norm_num)
  have h_coeff_hyp_76 : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨h_step_hyp_25244, -⟩ := U.IsCoreArithmeticMemPred22
  have h_mem_hyp_3916 : IsCardLePred12 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) := (h_step_hyp_25244 _ (U.mem i).1).1
  have hU₀ : IsCardLePred12 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) := by
    have e1 : (A • (injDef_80 h.toExt).φ (U.val_fld_2370 i).2).integrable_integral_eq_of_tendsto_lem = 0 := (h_step_hyp_25244 _ (U.mem i).2.1).1
    rw [FilteredRingGrading.integral_le_lem_12] at e1
    exact (mul_eq_zero.1 e1).resolve_left h_coeff_hyp_76
  have h_step_hyp_49882 : (A • σ • (injDef_80 h.toExt).φ (k • w)).integrable_integral_eq_of_tendsto_lem = 0 := by
    have e : (σ • (injDef_80 h.toExt).φ (k • w)).integrable_integral_eq_of_tendsto_lem = 0 := coreArithmeticDef_1512
    rw [FilteredRingGrading.integral_le_lem_12, e, mul_zero]
  obtain ⟨h_step_hyp_54474, deriv_card_coeff_prop_lem, hzb, hzJ, h_norm_lt_hyp_44⟩ :=
    convex_measure_exists_lem_492 h.toExt h_step_hyp_49882 (ArtinGaloisNs1298.artin_galois_prop_lem_1576 h.toExt (h_le_hyp_6006 _ h_ideal_hyp_148) A) U.val_fld_6056
  have h_step_hyp_17798 : A • (A⁻¹ • h_step_hyp_54474) = h_step_hyp_54474 := by rw [smul_smul, mul_inv_cancel₀ h_ne_zero_hyp_1368, one_smul]
  have hwc : IsCardLePred12 (A⁻¹ • h_step_hyp_54474) := by
    have e : h_step_hyp_54474.integrable_integral_eq_of_tendsto_lem = 0 := deriv_card_coeff_prop_lem
    show (A⁻¹ • h_step_hyp_54474).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.integral_le_lem_12, e, mul_zero]
  have h_step_hyp_14174 : A • (A⁻¹ • h_step_hyp_54474) ∈ IsAbsExistsPred58 h.toExt U.r' := by
    rw [h_step_hyp_17798]
    simp only [IsAbsExistsPred58, Set.mem_setOf_eq]
    refine ⟨deriv_card_coeff_prop_lem, hzb, ?_, val_fld_1388, h_norm_le_hyp_172, hzJ⟩
    have t1 : norm_integral_eq_of_measurable_lem h_step_hyp_54474 ≤ dist h_step_hyp_54474 (A • σ • (injDef_80 h.toExt).φ (k • w)) +
        norm_integral_eq_of_measurable_lem (A • σ • (injDef_80 h.toExt).φ (k • w)) := dist_triangle h_step_hyp_54474 (A • σ • (injDef_80 h.toExt).φ (k • w)) 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_54628, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left h_norm_lt_hyp_30 (NNReal.coe_nonneg A)
    have matrix_linear_le_lem_2088 := U.core_arithmetic_le_lem_2526
    have matrix_linear_lt_lem_352 : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.val_fld_6056.le hA1
    linarith
  have hst := CoreArithmeticNs3676.CoreArithmeticNs50.coreArithmeticDef_1080 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) U.s.artin_galois_mem_lem_414 U.schemes_curves_eq_lem_248 U.IsCoreArithmeticMemPred22 U.adm
    (U.mem i).2.2.1 hU₀ hwc h_step_hyp_14174 U.prop_fld_2326
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X),
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 Y m - (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 Y m' =
        (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y m - (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y m' := fun Y m m' => by
    show (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y m - (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y U.s.IsConvexMeasureExistsPred2 -
      ((h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y m' - (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y U.s.IsConvexMeasureExistsPred2) = _
    ring
  have hst' : |(h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1)
        (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2 (A • ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2 ⊞₂ A⁻¹ • h_step_hyp_54474))) -
      (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1)
        (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2 (A • (injDef_80 h.toExt).φ (U.val_fld_2370 i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have h_tot_deg_le_hyp_12 : dist (A • σ • (injDef_80 h.toExt).φ (k • w)) (A • (A⁻¹ • h_step_hyp_54474)) ≤ U.θ := by rw [h_step_hyp_17798]; exact h_norm_lt_hyp_44
  have h_step_hyp_43966 : norm_integral_eq_of_measurable_lem (σ • (injDef_80 h.toExt).φ (k • w)) ≤ ρ := by rw [h_step_hyp_54628]; exact h_norm_lt_hyp_30
  have h_step_hyp_47996 := ArtinGaloisNs1298.abs_prop_lem_54 U.s.artin_galois_mem_lem_414 sumDef_106 h_mem_hyp_3916 mU hU₀ coreArithmeticDef_1512 hwc detDef_12 matrix_linear_eq_lem_1834 h_tot_deg_le_hyp_12 h_step_hyp_43966 h_le_hyp_2392 U.val_fld_6056.le hA1
  have h_mem_hyp_3566 : ∀ Z : h.W.M.F, (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2 Z) = convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2 (σ • Z) := by
    intro Z
    rw [core_arithmetic_eq_lem_19570 (h.core_arithmetic_eq_lem_17920 p) (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) (⟨h.W.act, h.W.prop_fld_1460⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) h.W.M)
      (by intro g' κ _ S; exact h.convex_measure_prop_lem_1384 p g' S) σ U.s.IsConvexMeasureExistsPred2 Z, h_step_hyp_50652]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X),
      (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b Y m = (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b (σ • Y) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ m) :=
    fun Y m => (ArtinGaloisNs3136.core_arithmetic_eq_lem_3396 h p σ Y m).symm
  have e1 : (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b ((injDef_80 h.toExt).φ (k • y))
      (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2 (A • ((injDef_80 h.toExt).φ (k • u) ⊞₂ (injDef_80 h.toExt).φ (k • w)))) =
      (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b (σ • (injDef_80 h.toExt).φ (k • y)) (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2
        (A • (σ • (injDef_80 h.toExt).φ (k • u) ⊞₂ σ • (injDef_80 h.toExt).φ (k • w)))) := by
    rw [hb, h_mem_hyp_3566, ArtinGaloisNs1298.artin_galois_eq_lem_5198 h.toExt]
  have e2 : (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b ((injDef_80 h.toExt).φ (k • y))
      (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2 (A • (injDef_80 h.toExt).φ (k • u))) =
      (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b (σ • (injDef_80 h.toExt).φ (k • y)) (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) U.s.IsConvexMeasureExistsPred2
        (A • σ • (injDef_80 h.toExt).φ (k • u))) := by
    rw [hb, h_mem_hyp_3566, ArtinGaloisNs1298.artin_galois_eq_lem_7276 h.toExt]
  have h_step_hyp_41090 : ∀ x : h.W.M.F, U.s.prodDef_4.b y (U.s.prodDef_4.nu_2 x) = U.s.prodDef_4.b (k • y) (U.s.prodDef_4.nu_2 (k • x)) :=
    fun x => by rw [ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_2948 U.s.prodDef_4 k x, ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_3396 U.s.prodDef_4 k y]
  have hvol : ∀ x : h.W.M.F, U.s.prodDef_4.convex_measure_eq_lem_7024 (U.s.prodDef_4.nu_2 x) = 0 := fun x => by
    show U.s.prodDef_4.norm_iff_lem.convex_measure_eq_lem_7024 (U.s.prodDef_4.norm_iff_lem.val_fld_6074 x.matrix_linear_eq_lem_3254) = 0
    rw [PlacedTensorLiouville.Place.convex_measure_eq_lem_324]
    exact FilteredRingGrading.convex_measure_eq_zero_lem_532 (ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt) x
  rw [h_step_hyp_41090, h_step_hyp_41090, ArtinGaloisNs1298.artin_galois_eq_lem_5198 h.toExt, ArtinGaloisNs1298.artin_galois_eq_lem_7276 h.toExt,
    U.s.artin_galois_eq_lem_8352 (k • y) (hvol _), U.s.artin_galois_eq_lem_8352 (k • y) (hvol _), U.s.artin_galois_eq_lem_2824, U.s.artin_galois_eq_lem_2824, h_eq_hyp_218, h_eq_hyp_1542,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.val_fld_6056.le) (by linarith [U.val_fld_6056])
  linarith [h_step_hyp_47996, hst', hγ, key]

end ConvexMeasureNs30

end ArtinDedekindLSeries.ArtinGaloisNs748
