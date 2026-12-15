module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureLe
public import Proofs.CombinatoricsGraph.ConvexMeasureCubeNsCellsPolynomialRingsLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureCubeNs
open ConvexMeasureNs826 CoreArithmeticNs170

section Cube
variable {B : Type} [Fintype B]
def convexMeasureDef_696 (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem measurable_iff_lem {x y : ℝ} {v : B → ℝ} : v ∈ convexMeasureDef_696 B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [convexMeasureDef_696, Set.mem_univ_pi, Set.mem_Icc]

theorem measurable_card_le_lem (x y : ℝ) : MeasurableSet (convexMeasureDef_696 B x y) := .univ_pi fun _ => measurableSet_Icc

theorem card_eq_lem_594 {x y : ℝ} (h : x ≤ y) : volume.real (convexMeasureDef_696 B x y) = (y - x) ^ Fintype.card B := by
  rw [convexMeasureDef_696, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ConvexMeasureNs860 dep)

abbrev IsConvexMeasureLePred64 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem card_le_lem_928 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : 1 ≤ IsConvexMeasureLePred64 S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem combinatorics_graph_le_lem_22 : 100 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.card_le_lem_534]

theorem card_le_lem_356 : 0 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem card_le_lem_534 : S.P.ε ≤ 1 / 100 := by linarith [combinatorics_graph_le_lem_22 S, card_le_lem_356 S]

theorem convex_measure_le_lem_1752 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (card_le_lem_534 S) S.convex_measure_le_lem_744.le
  linarith [S.ok.abelian_heights_eq_lem_1160]

theorem convex_measure_le_lem_2500 {t d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (h : d ∈ S.core_arithmetic_le_lem t) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    t β / IsConvexMeasureLePred64 S β ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β < t β / IsConvexMeasureLePred64 S β + 1 := by
  obtain ⟨low, high⟩ := S.convex_measure_iff_lem_52.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (card_le_lem_928 S β))).2 (card_le_lem_928 S β))

def IsConvexMeasureIffPred2 (a : ℝ) : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) := ⋃ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ, S.core_arithmetic_le_lem t

variable {S} {a : ℝ}

theorem convex_measure_le_lem_606 {d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} : d ∈ IsConvexMeasureIffPred2 S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.mvpoly_poly_det_exists_lem_2 = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [IsConvexMeasureIffPred2, Set.mem_iUnion, core_arithmetic_iff_lem (card_le_lem_928 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem convex_measure_le_lem_4012 {d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (h : d ∈ IsConvexMeasureIffPred2 S a) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    a ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β < a + S.P.Δ + 1 := by
  simp only [IsConvexMeasureIffPred2, Set.mem_iUnion, core_arithmetic_iff_lem (card_le_lem_928 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2500 S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem convex_measure_mem_lem_24 {d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (h : ∀ β, a + 1 ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β < a + S.P.Δ) :
    d ∈ IsConvexMeasureIffPred2 S a := by
  have own : d ∈ S.core_arithmetic_le_lem fun β => d β / S.p ^ S.mvpoly_poly_det_exists_lem_2 := fun _ => rfl
  refine convex_measure_le_lem_606.2 fun β => ⟨_, rfl, ?_⟩
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2500 S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem sum_mem_lem_878 {Z : S.m.N.Sub Unit} (h : S.m.a.G.MatrixLinearNs130 Z) :
    matrixLinearDef_900 (Z ⊓ S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a)) = ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ, matrixLinearDef_900 (Z ⊓ S.abelianHeightsDef_4 t) :=
  h.sum_mem_of_disjoint_lem_2 _ _ fun _ _ _ _ coeff_ne_zero_of_val_lem => Set.disjoint_left.2 fun _ hd hd' =>
    coeff_ne_zero_of_val_lem (funext fun β => (hd β).symm.trans (hd' β))

theorem convex_measure_eq_of_measurable_lem_96 {E : Set (ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep))} (hE : MeasurableSet E) :
    matrixLinearDef_900 (S.X.C.cell E) = (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.measurable_eq_fld_4 E hE, convex_measure_eq_lem_1920]

theorem convex_measure_le_lem_4200 : S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a) ≤
    S.m.lift (S.X.C.cell (S.P.absDef_334 (convexMeasureDef_696 _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.combinatorics_graph_le_lem_32 fun d hd => (S.m.abs_le_lem_954 d).trans (S.m.mono ?_)
  refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_abs_lt_lem.inter ?_) (S.P.measurable_card_abs_le_lem (measurable_card_le_lem _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, measurable_iff_lem.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_eq_lem_226).sub_const _).abs measurable_const
  · have sum_ne_zero_of_abs_lem := abs_le.1 (hω.2 β)
    have h_eq_hyp_6748 := convex_measure_le_lem_4012 hd β
    constructor <;> linarith

theorem convex_measure_le_lem_2596 : S.m.lift (S.X.C.cell (S.P.absDef_334 (convexMeasureDef_696 _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a) := by
  refine (S.m.abs_exists_of_measurable_lem_4 _ (S.P.measurable_card_abs_le_lem (measurable_card_le_lem _ _))).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine convex_measure_mem_lem_24 fun β => ?_
  have sum_ne_zero_of_abs_lem := abs_le.1 (hd β)
  have h_eq_hyp_4298 := measurable_iff_lem.1 hω.1.2 β
  constructor <;> linarith

theorem convex_measure_subset_lem_14 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.absDef_334 (convexMeasureDef_696 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.PolynomialRingsNs1660 := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have h_eq_hyp_4298 := measurable_iff_lem.1 hω.2 β
  simp only [ConvexMeasureNs1122.y, polynomial_rings_eq_lem_2610] at level h_eq_hyp_4298
  constructor <;> linarith [S.convex_measure_le_lem_1602, S.ok.prop_fld_1190, S.convex_measure_le_lem_744]

theorem card_le_of_inj_lem_6 {E : Set (ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.PolynomialRingsNs1660) :
    (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real E ≤ matrixLinearDef_900 (S.m.lift (S.X.C.cell E)) := by
  have matrixLinearDef_862 : E ∩ S.P.CoreArithmeticNs918 = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have h_step_hyp_29470 : E ∩ (S.P.CoreArithmeticNs918 \ S.P.PolynomialRingsNs1660) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.prop_fld_1546 (S.X.C.cell E)
  rwa [CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← S.X.C.measurable_eq_fld _ _ hE S.P.measurable_eq_lem_112,
    ← S.X.C.measurable_eq_fld _ _ hE (S.P.measurable_eq_lem_112.diff S.P.measurable_abs_lt_lem), matrixLinearDef_862, h_step_hyp_29470, S.X.C.measurable_le_lem_26, convex_measure_eq_zero_lem_754,
    sub_zero, convex_measure_eq_of_measurable_lem_96 hE] at this

theorem inj_card_eq_zero_lem_2 {E : Set (ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep))} (hE : MeasurableSet E) : matrixLinearDef_900 (S.m.lift (S.X.C.cell E)) ≤
    (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  have h₁ := S.m.log_le_lem_776 (S.X.C.cell E)
  have h₂ : matrixLinearDef_900 (S.X.C.cell E ⊓ S.X.M S.P) ≤ matrixLinearDef_900 (S.X.C.cell E) := core_arithmetic_le_lem_1328 inf_le_left
  linarith [matrix_le_lem_220 (S.X.C.cell E ⊓ S.X.CoreArithmeticNs98 S.P), convex_measure_eq_of_measurable_lem_96 (S := S) hE]

theorem card_le_lem_398 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : matrixLinearDef_900 (S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a)) ≤
    (1 + (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  have hΔ := S.convex_measure_le_lem_1602
  have hb := combinatorics_graph_le_lem_22 S
  have hb₀ := card_le_lem_356 S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_le_fld_2 (convexMeasureDef_696 _ (a - 2) (a + S.P.Δ + 3)) (measurable_card_le_lem _ _) fun x hx β => by
    constructor <;> linarith [(measurable_iff_lem.1 hx β).1, (measurable_iff_lem.1 hx β).2, convex_measure_le_lem_1752 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ _ :=
    combinatorics_graph_le_lem_4 (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134]) (by linarith)
  rw [card_eq_lem_594 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (core_arithmetic_le_lem_1328 (convex_measure_le_lem_4200 (a := a))).trans (inj_card_eq_zero_lem_2 (S.P.measurable_card_abs_le_lem (measurable_card_le_lem _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * (1 + 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem card_le_lem_996 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) ≤
      matrixLinearDef_900 (S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a)) := by
  have hΔ := S.convex_measure_le_lem_1602
  have hb := combinatorics_graph_le_lem_22 S
  have hb₀ := card_le_lem_356 S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_le_fld_2 (convexMeasureDef_696 _ (a + 3) (a + S.P.Δ - 3)) (measurable_card_le_lem _ _) fun x hx β => by
    constructor <;> linarith [(measurable_iff_lem.1 hx β).1, (measurable_iff_lem.1 hx β).2, convex_measure_le_lem_1752 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) :=
    combinatorics_graph_le_lem_2068 (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134])
  rw [card_eq_lem_594 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (card_le_of_inj_lem_6 (S.P.measurable_card_abs_le_lem (measurable_card_le_lem _ _)) (convex_measure_subset_lem_14 ha ha')).trans
    (core_arithmetic_le_lem_1328 convex_measure_le_lem_2596)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * (1 - Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureCubeNs
