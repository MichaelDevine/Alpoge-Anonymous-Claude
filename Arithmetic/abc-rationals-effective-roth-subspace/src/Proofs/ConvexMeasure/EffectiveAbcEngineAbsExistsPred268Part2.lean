import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearPolyNs4PolyMatrixLinear668

open MeasureTheory
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

private def IsAbsExistsPred268 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) : Set (ConvexMeasureSitesNs B) :=
  {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem convex_measure_prop_lem_1444 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} (hω : ω ∈ P.PolynomialRingsNs1660) :
    ∃ h : B → ℕ, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β := by
  refine ⟨fun β => (CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β).toNat, fun β => ?_⟩
  have core_arithmetic_eq_lem_15176 := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [polynomial_rings_eq_lem_2610] at core_arithmetic_eq_lem_15176
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem]
  omega

private theorem convex_measure_mem_of_measurable_lem_8 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)}
    (hE : MeasurableSet E) :
    X.e E ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  ⟨(X.measurable_disjoint_iff_lem_2.2.2.2.2 _).1 (X.C.measurable_iff_lem_8 P.measurable_eq_lem_112) E hE,
    (X.measurable_disjoint_iff_lem_2.2.2.2.2 _).1 (X.C.measurable_iff_lem_8 (P.measurable_eq_lem_112.diff P.measurable_abs_lt_lem)) E hE⟩

private def measurableDef_8 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (E : Set (ConvexMeasureSitesNs B)) : (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282 :=
  MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (X.e E)

private theorem convex_measure_eq_of_measurable_lem_138 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)}
    (hE : MeasurableSet E) :
    Sub.matrixLinearDef_58 (measurableDef_8 X P E) ⊤ = X.mvpoly_poly_eq_lem_4 P (X.C.cell (E ∩ P.CoreArithmeticNs918)) := by
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have cut : (X.M P).matrixLinearDef_58 (X.e E) = X.C.cell (E ∩ P.CoreArithmeticNs918) := by
    rw [CoreArithmeticNs1034.M, ← X.measurable_disjoint_iff_lem_2.2.2.2.1 P.CoreArithmeticNs918 hM, ← Sub.matrix_linear_eq_lem_2128, ← X.measurable_disjoint_iff_lem_2.2.1 E P.CoreArithmeticNs918 hE hM,
      X.measurable_disjoint_iff_lem_2.2.2.2.1 _ (hE.inter hM)]
  rw [← MatrixLinearPolyNs4.matrix_linear_eq_lem_10688 (X.convex_measure_le_lem_2610 P), measurableDef_8,
    MatrixLinearPolyNs4.matrix_linear_eq_lem_13390 (convex_measure_mem_of_measurable_lem_8 X P hE) le_rfl, cut]

private theorem convex_measure_le_of_measurable_lem_8 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) {S : Ω.Sub Unit}
    (hS : X.C.ConvexMeasureShiftNs2 S) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) :
    (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (measurableDef_8 X P E) ≤ X.mvpoly_poly_eq_lem_4 P S := by
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have key : ∀ T : Ω.Sub Unit, X.C.ConvexMeasureShiftNs2 T → T.matrixLinearDef_58 (X.e E) ≤ T := fun T hT =>
    (X.measurable_disjoint_iff_lem_2.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).matrixLinearDef_58 (X.e E) ≤ X.M P := key _ (X.C.measurable_iff_lem_8 hM)
  have h_le_hyp_4358 : (X.CoreArithmeticNs98 P).matrixLinearDef_58 (X.e E) ≤ X.CoreArithmeticNs98 P :=
    key _ (X.C.measurable_iff_lem_8 (hM.diff P.measurable_abs_lt_lem))
  have hSM : (S ⊓ X.M P).matrixLinearDef_58 (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ inf_le_left).trans (key S hS))
      ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ inf_le_right).trans hMk)
  rw [CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, ← MatrixLinearPolyNs4.matrix_linear_eq_lem_5164 (X.convex_measure_le_lem_2610 P) S, measurableDef_8,
    MatrixLinearPolyNs4.matrix_linear_eq_lem_13390 (convex_measure_mem_of_measurable_lem_8 X P hE) (sup_le inf_le_right (X.convex_measure_le_lem_2610 P))]
  exact (convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit).mono
    ((Sub.submodule_eq_lem_330 (X.e E)).l_sup.trans_le (sup_le_sup hSM h_le_hyp_4358))

theorem measurable_eq_lem_50 : IsPrimeAbsExistsPred := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hK : MeasurableSet (P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) := hM.diff P.measurable_abs_lt_lem
  have h_lin_indep_not_hyp : Measurable (CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D : ConvexMeasureSitesNs B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have h_step_hyp_26934 : ∀ H : Set (B → ℕ), MeasurableSet (IsAbsExistsPred268 (p := p) P D H) := fun H =>
    h_lin_indep_not_hyp (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := IsAbsExistsPred268 (p := p) P D {i}
  set F := IsAbsExistsPred268 (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := h_step_hyp_26934 _
  have hF : MeasurableSet F := h_step_hyp_26934 _
  have one : measurableDef_8 X P E + measurableDef_8 X P Eᶜ = 1 := by
    rw [measurableDef_8, measurableDef_8,
      ← MatrixLinearPolyNs4.matrix_eq_zero_lem_80 (convex_measure_mem_of_measurable_lem_8 X P hE) (convex_measure_mem_of_measurable_lem_8 X P hE.compl),
      ← X.measurable_disjoint_iff_lem_2.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.measurable_disjoint_iff_lem_2.1,
      MatrixLinearPolyNs4.core_arithmetic_eq_lem_248]
  have h_step_hyp_41262 : Sub.matrixLinearDef_58 (measurableDef_8 X P E) ⊤ ≤ G.core_arithmetic_prop_lem_12 {i} := by
    rw [convex_measure_eq_of_measurable_lem_138 X P hE, hG]
    exact (convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit).mono
      (X.C.convex_measure_le_of_measurable_lem_48 (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.CoreArithmeticNs918 ⊆ F ∩ P.CoreArithmeticNs918 ∪ P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660 := by
    rintro ω ⟨hω, h_le_hyp_3392⟩
    by_cases hR : ω ∈ P.PolynomialRingsNs1660
    · obtain ⟨h, artin_galois_eq_lem_8148⟩ := convex_measure_prop_lem_1444 (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, artin_galois_eq_lem_8148⟩, h_le_hyp_3392⟩
      rw [artin_galois_eq_lem_8148 β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨h_le_hyp_3392, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.CoreArithmeticNs918) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.CoreArithmeticNs98 P := by
    rw [CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← X.C.measurable_eq_fld _ _ hF hM, ← X.C.measurable_eq_fld_2 _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.convex_measure_le_of_measurable_lem_48 (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have polynomial_rings_eq_lem_5324 : Sub.matrixLinearDef_58 (measurableDef_8 X P Eᶜ) ⊤ ≤ G.core_arithmetic_prop_lem_12 {i}ᶜ := by
    rw [convex_measure_eq_of_measurable_lem_138 X P hE.compl, hG, MatrixLinearPolyNs4.matrix_linear_iff_lem_606]
    exact cells
  have matrix_linear_eq_zero_lem_1066 : G.card_abs_prod_le_lem ∅ = 0 := by simp [MatrixLinearNs1280.card_abs_prod_le_lem]
  have artin_galois_eq_zero_lem_958 : G.π i * measurableDef_8 X P Eᶜ = 0 := by
    rw [← ConvexMeasureNs2020.core_arithmetic_iff_lem_976, ← le_bot_iff, Sub.matrix_linear_eq_lem_2128]
    refine (ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ polynomial_rings_eq_lem_5324).trans (le_of_eq ?_)
    rw [MatrixLinearNs1280.core_arithmetic_prop_lem_12, ← Sub.matrix_linear_eq_lem_2128, ← G.supp_eq_lem_60, G.matrix_linear_lt_lem_34, Set.inter_compl_self, matrix_linear_eq_zero_lem_1066,
      ConvexMeasureNs2020.core_arithmetic_iff_lem_976]
  have h_step_hyp_31968 : G.card_abs_prod_le_lem {i}ᶜ * measurableDef_8 X P E = 0 := by
    rw [← ConvexMeasureNs2020.core_arithmetic_iff_lem_976, ← le_bot_iff, Sub.matrix_linear_eq_lem_2128]
    refine (ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ h_step_hyp_41262).trans (le_of_eq ?_)
    rw [MatrixLinearNs1280.core_arithmetic_prop_lem_12, ← Sub.matrix_linear_eq_lem_2128, G.matrix_linear_lt_lem_34, Set.compl_inter_self, matrix_linear_eq_zero_lem_1066,
      ConvexMeasureNs2020.core_arithmetic_iff_lem_976]
  have split : G.π i + G.card_abs_prod_le_lem {i}ᶜ = 1 := by
    rw [← G.supp_eq_lem_60, ← G.matrix_linear_lt_of_disjoint_lem disjoint_compl_right, Set.union_compl_self, G.disjoint_eq_lem_24]
  have eq : G.π i = measurableDef_8 X P E :=
    calc G.π i = G.π i * (measurableDef_8 X P E + measurableDef_8 X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * measurableDef_8 X P E := by rw [mul_add, artin_galois_eq_zero_lem_958, add_zero]
      _ = (G.π i + G.card_abs_prod_le_lem {i}ᶜ) * measurableDef_8 X P E := by rw [add_mul, h_step_hyp_31968, add_zero]
      _ = measurableDef_8 X P E := by rw [split, one_mul]
  rw [eq]
  exact convex_measure_le_of_measurable_lem_8 X P hS hE

end Arithmetic2.EffectiveAbcEngine
