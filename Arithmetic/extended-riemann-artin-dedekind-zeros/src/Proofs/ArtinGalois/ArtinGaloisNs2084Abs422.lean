module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs736ArtinGalois1478
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2084
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def absDef_422 {M : ℕ} (norm_le_lem matrix_linear_le_lem_1332 : ℕ) : Option (Fin M) → ℕ
  | none => norm_le_lem
  | some _ => matrix_linear_le_lem_1332

instance h_step_hyp_56912 {M norm_le_lem matrix_linear_le_lem_1332 : ℕ} [NeZero norm_le_lem] [NeZero matrix_linear_le_lem_1332] :
    ∀ i : Option (Fin M), NeZero (absDef_422 (M := M) norm_le_lem matrix_linear_le_lem_1332 i)
  | none => ‹_›
  | some _ => ‹_›

def absDef_196 {D : Type} {M norm_le_lem matrix_linear_le_lem_1332 : ℕ} (U : towerBound → convexMeasureDef_696 D norm_le_lem) (T : Fin M → towerBound → convexMeasureDef_696 D matrix_linear_le_lem_1332) :
    ∀ i : Option (Fin M), towerBound → convexMeasureDef_696 D (absDef_422 norm_le_lem matrix_linear_le_lem_1332 i)
  | none => U
  | some k => T k

def artinGaloisDef_570 (D : Type) (M norm_le_lem matrix_linear_le_lem_1332 : ℕ) :
    (convexMeasureDef_696 D norm_le_lem × (Fin M → convexMeasureDef_696 D matrix_linear_le_lem_1332)) ≃ ∀ i : Option (Fin M), convexMeasureDef_696 D (absDef_422 norm_le_lem matrix_linear_le_lem_1332 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def absDef_388 {M : ℕ} (a b : ConvexMeasureNs884 L) : Option (Fin M) → ConvexMeasureNs884 L
  | none => a
  | some _ => b

theorem artin_galois_le_lem_982 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : towerBound → convexMeasureDef_696 E.w.D F.q,
      MatrixLinearNs1134 (fun ω => (X₀ ω, fun k => F.CombinatoricsGraphNs270 k ω)) →
      ConvexMeasurePermNs E.w.toExt E.sc.T F.artinGaloisDef_1116 ∧ ConvexMeasurePermNs E.w.toExt E.sc.T (artinGaloisDef_458 F) ∧
        dist (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F)) Chain2.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ArtinDedekindLSeries.ArtinGaloisNs736.card_le_lem_46 (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2484 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨h_eq_hyp_5914, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have polynomial_rings_eq_lem_7266 : E.ArtinGaloisNs1154 F.m F.y F.q₁ := h_eq_hyp_5914 F.y (by simp) F.q₁ (by simp)
  have fs : E.ArtinGaloisNs1154 F.m F.s F.q₁ := h_eq_hyp_5914 F.s (by simp) F.q₁ (by simp)
  have abelianHeightsDef_16 : E.ArtinGaloisNs1154 F.m F.deriv_coeff_abs_mem_lem F.q := h_eq_hyp_5914 F.deriv_coeff_abs_mem_lem (by simp) F.q (by simp)
  let matrixDef_688 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (absDef_422 F.q F.q₁ i) := absDef_196 X₀ F.CombinatoricsGraphNs270
  have matrix_eq_zero_lem_168 : MatrixLinearNs1134 fun ω i => matrixDef_688 i ω := by
    have h' := convex_measure_eq_lem_4042 hU (artinGaloisDef_570 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := convex_measure_iff_lem_316.1 matrix_eq_zero_lem_168
  have h_le_hyp_9648 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ val_fld_588
  have h_le_hyp_7514 : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have h_card_hyp_162 : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact AnalyticZeroFree.disjoint_eq_zero_lem_2 u
  have core_arithmetic_eq_lem_5888 : ∀ a : ConvexMeasureNs884 L, E.ArtinGaloisNs1154 F.m a F.q₁ →
      ConvexMeasurePermNs E.w.toExt E.sc.T (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 k)) := by
    intro a ha
    have ht := h₁ E h_step_hyp_23638 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.CombinatoricsGraphNs270 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact h_le_hyp_7514) h_card_hyp_162 (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, convex_measure_eq_lem_2852] using ht.1
  have hfo : ∀ i, E.ArtinGaloisNs1154 F.m (absDef_388 (M := F.M) F.deriv_coeff_abs_mem_lem F.s i) (absDef_422 F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact abelianHeightsDef_16
    · exact fs
  have polynomial_rings_le_lem_24 := h₁ E h_step_hyp_23638 (ν := Option (Fin F.M)) (μ := Empty) F.m (absDef_388 F.deriv_coeff_abs_mem_lem F.s) (absDef_422 F.q F.q₁) matrixDef_688
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) h_card_hyp_162 hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (absDef_388 F.deriv_coeff_abs_mem_lem F.s i) (absDef_422 F.q F.q₁ i) (matrixDef_688 i)) ∧
      ConvexMeasureConeNs2 (matrixDef_688 i) (E.ℛ.matrix_linear_exists_lem_470 (absDef_388 F.deriv_coeff_abs_mem_lem F.s i) (absDef_422 F.q F.q₁ i) (matrixDef_688 i)) := by
    intro i
    have hTm : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (absDef_388 F.deriv_coeff_abs_mem_lem F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.coreArithmeticDef_824 (matrixDef_688 i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (matrixDef_688 i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : core_arithmetic_prop_lem_1546 Finset.univ (fun i => E.ℛ.matrix_linear_exists_lem_470 (absDef_388 F.deriv_coeff_abs_mem_lem F.s i) (absDef_422 F.q F.q₁ i) (matrixDef_688 i)) =
      E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F := by
    rw [huniv, convex_measure_eq_lem_5106 h_step_hyp_13302 (by simp) (fun i _ => hmem i),
      AnalyticZeroFree.core_arithmetic_eq_lem_23300 h_step_hyp_13302 _ _ (fun i _ => hmem i)]
    rfl
  have val_fld_3972 : ConvexMeasurePermNs E.w.toExt E.sc.T (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F) := by
    rw [← hsum]
    simpa only [one_smul, h0, convex_measure_eq_lem_2852] using polynomial_rings_le_lem_24.1
  refine ⟨core_arithmetic_eq_lem_5888 F.y polynomial_rings_eq_lem_7266, core_arithmetic_eq_lem_5888 F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.norm_iff_lem.abs_eq_zero_lem_38 _)) ?_
  refine (FilteredRingGrading.matrix_linear_le_lem_668 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _).trans ?_
  rw [convex_measure_eq_lem_6884]
  exact mul_le_mul_of_nonneg_left val_fld_3972.2 (NNReal.coe_nonneg _)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2084

end
