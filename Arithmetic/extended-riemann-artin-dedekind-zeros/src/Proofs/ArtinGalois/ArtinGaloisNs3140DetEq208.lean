module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.SchemesCurvesNs564LogHeightLe
public import Proofs.ArtinGalois.ArtinGaloisNs3140SumMem1982
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart15
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart6
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem det_eq_lem_208 (μ : Type) [Fintype μ] [DecidableEq μ] : (IsMatrixNePred2 μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (IsMatrixNePred2 μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, IsMatrixNePred2, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem artin_galois_prop_of_card_lem_34 (hH : Quantitative.IsExpGaloisExistsPred L) (h_step_hyp_7524 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : ArtinGaloisNs950 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.IsArtinGaloisNeZeroPred16 f f' →
        ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, ConvexMeasureNs1540 E.w E.sc m (q i)) →
        (∀ i, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (q i)) → E.IsArtinGaloisPropPred54 X →
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : ArtinGaloisNs950 L) (a c : Option μ → ConvexMeasureNs884 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), G = 1 ∨ G = IsMatrixNePred2 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.IsArtinGaloisNeZeroPred16 f f' →
      ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.IsSubmoduleIffPred f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.IsSubmoduleIffPred f' τ j μ') →
      (∀ i, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (q i)) → (∀ i, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (q' i)) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (W i) ω ≠
        E.matrixDef_884 G (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') X i ω) ≤ E.sc.τ / 16) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := log_height_le_lem (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := matrix_card_le_lem_24 (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := artin_galois_le_lem_1422 (L := L) k₁
  obtain ⟨c₄, h₄⟩ := h_step_hyp_7524 κ (k + 1)
  obtain ⟨h_step_hyp_20200, h₅⟩ := artin_galois_le_lem_3648 hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := card_le_lem_878 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 h_mem_hyp_2948 hmn hf hf' h_mem_hyp_672 h_le_hyp_7034 hFa hFc hac hcc h_ideal_hyp_96 h_step_hyp_57936 hX hW
    hres
  have h_step_hyp_2238 : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆ → E.ConvexMeasureSitesNs2 c' := fun c' h => hE.mono h
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 h)
  have schemes_curves_mem_lem_272 : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have core_arithmetic_eq_lem_1694 : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have prop_fld_1940 : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have h_step_hyp_21522 : ∀ g : ArtinGaloisNs950 L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, ConvexMeasureNs1540 E.w E.sc m q₀ → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg, hq⟩
  have h_step_hyp_34802 : ∀ g : ArtinGaloisNs950 L, (∀ τ j, g τ j ≤ m) → E.matrix_linear_eq_lem_60 g ≤ E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' →
      E.ArtinGaloisNs1166 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.IsSubmoduleIffPred g) := by
    intro g hg hgt
    obtain ⟨F, h_step_hyp_46828, h_norm_lt_hyp_86⟩ := matrix_exists_of_card_lem E m g hg
    have h_lt_hyp_1384 : (E.matrix_linear_eq_lem_60 g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.matrix_linear_eq_lem_60 g : ℝ) ≤ ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ)) h_le_hyp_7034
    have hR := h₅ E (h_step_hyp_2238 h_step_hyp_20200 (by omega)) m (E.matrix_linear_eq_lem_60 g) (F (E.matrix_linear_eq_lem_60 g)) hm1 h_mem_hyp_2948 hmn h_lt_hyp_1384 ⟨F, h_step_hyp_46828, rfl⟩
    rw [core_arithmetic_eq_lem_25524 E h_norm_lt_hyp_86] at hR
    exact ArtinGaloisNs1166.mono le_rfl hgt le_rfl hR
  have h_poly_hyp_88 := h_step_hyp_34802 f hf (Nat.le_add_right _ _)
  have h_eq_hyp_5786 := h_step_hyp_34802 f' hf' (Nat.le_add_left _ _)
  have h_eq_hyp_5188 : ∀ i, E.ArtinGaloisNs1166 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (h_step_hyp_2238 c₃ (by omega)) m _ (a i) (E.IsSubmoduleIffPred f) hm1 h_mem_hyp_2948 hmn (hFa i).2.2.2.1 (ArtinGaloisNs1624.convex_measure_le_lem_3034 E hf) h_le_hyp_7034 (hac i)
      (ArtinGaloisNs1166.mono le_rfl le_rfl (hinv _ _ prop_fld_1940) h_poly_hyp_88)
  have h_le_hyp_12520 : ∀ i, E.ArtinGaloisNs1166 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (h_step_hyp_2238 c₃ (by omega)) m _ (c i) (E.IsSubmoduleIffPred f') hm1 h_mem_hyp_2948 hmn (hFc i).2.2.2.1 (ArtinGaloisNs1624.convex_measure_le_lem_3034 E hf') h_le_hyp_7034
      (hcc i) (ArtinGaloisNs1166.mono le_rfl le_rfl (hinv _ _ prop_fld_1940) h_eq_hyp_5786)
  have h_eq_hyp_2756 := ArtinGaloisNs1166.mono le_rfl le_rfl (hinv _ _ schemes_curves_mem_lem_272) h_poly_hyp_88
  have h_eq_hyp_1558 := ArtinGaloisNs1166.mono le_rfl le_rfl (hinv _ _ schemes_curves_mem_lem_272) h_eq_hyp_5786
  have h_step_hyp_23400 : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold IsMatrixNePred2; split_ifs <;> simp
  have h_det_le_hyp_4 : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact det_eq_lem_208 μ
  have h_step_hyp_63186 : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h_step_hyp_54514 : ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (W i) ω ≠
      E.matrixDef_884 1 (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.matrixDef_884 1 (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') W i ω = E.tensor_liouville_le_lem_2 (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (W i) ω := by
      intro ω
      simp [matrixDef_884, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [card_abs_prod_le_lem, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.core_arithmetic_lt_lem_244.le (by norm_num)
  have s1 := h₁ E (h_step_hyp_2238 c₁ (by omega)) m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') a c (E.IsSubmoduleIffPred f) G q q' q' X W W hcard h_le_hyp_7034 h_step_hyp_23400
    h_det_le_hyp_4 hFa (fun i => h_step_hyp_21522 f hf (q i) (hFa i).2.2.2.2) hFc hFc hac h_eq_hyp_5188 h_eq_hyp_2756 h_le_hyp_12520 h_ideal_hyp_96 h_step_hyp_57936 h_step_hyp_57936 hX hW hW hres hres
  have s2 := h₂ E (h_step_hyp_2238 c₂ (by omega)) m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (E.IsSubmoduleIffPred f) G q q' X W hG hcard h_le_hyp_7034
    (fun i => h_step_hyp_21522 f hf (q i) (hFa i).2.2.2.2) (fun i => h_step_hyp_21522 f hf (q' i) (hFc i).2.2.2.2)
    (ArtinGaloisNs1166.mono le_rfl le_rfl (hinv _ _ core_arithmetic_eq_lem_1694) h_poly_hyp_88) h_ideal_hyp_96 h_step_hyp_57936 hX hW hres
  have h_le_hyp_11416 := h₆ E (h_step_hyp_2238 c₆ (by omega)) m c q' W hcard hFc
    (fun i => (convex_measure_iff_lem_316.mp (show MatrixLinearNs1134 (fun o i => W i o) from hW)).1 i)
  have prop_fld_2238 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S)]
    exact h_le_hyp_11416
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), mul_one]
  have hmid : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) *
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul prop_fld_2238 (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q' W))
  have witt_subspace_eq_lem_2272 := h₁ E (h_step_hyp_2238 c₁ (by omega)) m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') c (fun _ => E.IsSubmoduleIffPred f) (E.IsSubmoduleIffPred f') 1 q' q' q' W W W
    hcard h_le_hyp_7034 h_step_hyp_63186 Matrix.det_one hFc (fun i => h_step_hyp_21522 f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => h_step_hyp_21522 f hf (q' i) (hFc i).2.2.2.2) (fun i => h_step_hyp_21522 f hf (q' i) (hFc i).2.2.2.2) hcc h_le_hyp_12520 h_eq_hyp_1558
    (fun _ => h_eq_hyp_2756) h_step_hyp_57936 h_step_hyp_57936 h_step_hyp_57936 hW hW hW h_step_hyp_54514 h_step_hyp_54514
  have witt_subspace_eq_lem_3180 := h₄ E (h_step_hyp_2238 c₄ (by omega)) m f f' q' W hcard hm1 h_mem_hyp_2948 hmn hf hf' h_mem_hyp_672 h_le_hyp_7034 (fun i => (hFc i).2.2.2.2)
    h_step_hyp_57936 hW
  have c1 := convex_measure_eq_lem_500 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W))
  have c2 := convex_measure_eq_lem_500 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f') q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_hyp_14122 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
      linarith [E.prop_fld_1142]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_14122 (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
