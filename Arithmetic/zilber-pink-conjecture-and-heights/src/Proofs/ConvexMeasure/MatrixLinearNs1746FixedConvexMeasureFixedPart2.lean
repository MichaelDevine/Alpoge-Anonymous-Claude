module

public import Proofs.ConvexMeasure.MatrixLinearNs1746PrimeSumEqPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
open ConvexMeasureNs826 CoreArithmeticNs170

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CoreArithmeticExtendNs4 L] {C : ConvexMeasureNs992 Ω L} {g : L ≃o L}
variable (C g) in
def ConvexMeasureFixedNs (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem ConvexMeasureFixedNs.convex_measure_eq_lem_2 {E F : Set Ω} (hE : ConvexMeasureFixedNs C g E) (hF : ConvexMeasureFixedNs C g F) :
    ConvexMeasureFixedNs C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.measurable_eq_fld _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem {E F : Set Ω} (hE : ConvexMeasureFixedNs C g E) (hF : ConvexMeasureFixedNs C g F) :
    ConvexMeasureFixedNs C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.measurable_eq_fld_2 _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem ConvexMeasureFixedNs.convex_measure_eq_lem_38 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ConvexMeasureFixedNs C g (E β)) :
    ConvexMeasureFixedNs C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.prop_fld_1436]⟩ (fun _ ha _ hb => ha.convex_measure_eq_lem_2 hb)
    fun β _ => h β
theorem ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem_2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ConvexMeasureFixedNs C g (E β)) :
    ConvexMeasureFixedNs C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.measurable_le_lem_26]⟩ (fun _ ha _ hb => ha.convex_measure_prop_of_measurable_lem hb)
    fun β _ => h β
end Fixed

section h_step_hyp_5040
variable {B : Type} [Fintype B] [DecidableEq B]
theorem convex_measure_eq_lem_6872 (β : B) (ω : ConvexMeasureSitesNs B) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 (Pi.single β 1) (Pi.single β 1) ω = polynomial_rings_eq_lem_2610 ω β := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [polynomial_rings_eq_lem_2610]
theorem sum_eq_lem_1432 (β : B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem sum_eq_lem_2156 (t : B → ℝ≥0) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
omit [DecidableEq B] in
theorem prime_sum_exists_lem (s : B → ℝ≥0) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} (X : CoreArithmeticNs1034 p Ω j κ)
  (P : ConvexMeasureNs1122)

theorem artin_galois_eq_lem_5160 (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, matrixLinearDef_900 (g S) = matrixLinearDef_900 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.CoreArithmeticNs16 P) = X.CoreArithmeticNs16 P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → ConvexMeasureFixedNs X.C g {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := fun s t c hst =>
    ⟨measurable_abs_le_lem_20 s t c, by rw [← X.matrix_lt_lem_96, hY, X.fix z s t c hst]⟩
  have core_arithmetic_eq_lem_15176 : ∀ c β, ConvexMeasureFixedNs X.C g {ω | c ≤ polynomial_rings_eq_lem_2610 ω β} := fun c β => by
    simpa only [convex_measure_eq_lem_6872] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, ConvexMeasureFixedNs X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [sum_eq_lem_1432] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : ConvexMeasureFixedNs X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sum_eq_lem_2156] using hfix 0 1 P.N zero_le
  have h_step_hyp_16080 : ConvexMeasureFixedNs X.C g P.CoreArithmeticNs918 := by
    convert ConvexMeasureFixedNs.convex_measure_eq_lem_38 fun β => (core_arithmetic_eq_lem_15176 P.A β).convex_measure_eq_lem_2 (hx β) using 1
    ext ω
    simp [ConvexMeasureNs1122.CoreArithmeticNs918]
  have h_step_hyp_18912 : ConvexMeasureFixedNs X.C g P.IsAbsSumExistsPred4 := by
    convert h_step_hyp_16080.convex_measure_eq_lem_2 ((ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem_2 fun β => core_arithmetic_eq_lem_15176 (P.A + P.Δ) β).convex_measure_prop_of_measurable_lem hn) using 1
    ext ω
    simp [ConvexMeasureNs1122.IsAbsSumExistsPred4]
  exact ⟨g, hlg, hY, h_step_hyp_16080.2, h_step_hyp_18912.2⟩

theorem convex_measure_eq_of_measurable_lem_96 {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) : matrixLinearDef_900 (X.C.cell E) = (convexMeasureDef_662 j κ).real E := by
  rw [← convex_measure_eq_lem_1920, X.C.measurable_eq_fld_4 E hE, X.law]

theorem abs_le_lem_236 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    matrixLinearDef_900 (X.M P ⊓ X.Y z s t c ⊔ X.CoreArithmeticNs16 P) =
      (convexMeasureDef_662 j κ).real (P.CoreArithmeticNs918 ∩ {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} ∪ P.IsAbsSumExistsPred4) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := artin_galois_eq_lem_5160 X P z
  have h_step_hyp_16080 := P.measurable_eq_lem_112 (B := B)
  have hL := measurable_abs_le_lem_20 s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.matrix_lt_lem_96, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs16,
    ← X.C.measurable_eq_fld _ _ h_step_hyp_16080 hL,
    ← X.C.measurable_eq_fld_2 _ _ (h_step_hyp_16080.inter hL) P.measurable_eq_lem_64,
    convex_measure_eq_of_measurable_lem_96 X ((h_step_hyp_16080.inter hL).union P.measurable_eq_lem_64)]

omit [DecidableEq B] in
theorem sum_le_lem_1348 {ω : ConvexMeasureSitesNs B} (h : ω ∈ P.CoreArithmeticNs918) (h' : ω ∉ P.IsAbsSumExistsPred4) :
    ω ∈ P.IsAbsLePred50 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [ConvexMeasureNs1122.IsAbsSumExistsPred4, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem card_le_lem_606 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    matrixLinearDef_900 (X.M P ⊓ X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (T.card * P.A - θ) ⊔ X.CoreArithmeticNs16 P) - matrixLinearDef_900 (X.CoreArithmeticNs16 P) ≤
      (convexMeasureDef_662 j κ).real (P.absDef_52 (MatrixLinearNs2330 (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [abs_le_lem_236, CoreArithmeticNs1034.CoreArithmeticNs16, convex_measure_eq_of_measurable_lem_96 X P.measurable_eq_lem_64, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨prod_prop_lem, hx, hN⟩ := sum_le_lem_1348 P hM hO
  refine ⟨prod_prop_lem, hx, hN, ?_⟩
  have hz := prime_sum_exists_lem (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) ω
  show ∑ β, (polynomial_rings_prop_of_mvpoly_poly_lem_412 T β : ℝ) * (ω β).2 ≤ _
  rw [sum_mem_lem_2068] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (prod_prop_lem β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem convex_measure_le_lem_3696 (t : B → ℝ≥0) (γ : ℝ) :
    matrixLinearDef_900 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.CoreArithmeticNs16 P) - matrixLinearDef_900 (X.CoreArithmeticNs16 P) ≤
      X.convexMeasureDef_642 P - (convexMeasureDef_662 j κ).real (P.absDef_52 (MatrixLinearNs2330 (fun β => t β) (γ - 1) P.N)) := by
  have h_step_hyp_16080 := P.measurable_eq_lem_112 (B := B)
  have h_step_hyp_18912 := P.measurable_eq_lem_64 (B := B)
  rw [abs_le_lem_236, CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs16, ← X.C.measurable_eq_fld _ _ h_step_hyp_16080 h_step_hyp_18912,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.IsAbsSumExistsPred4 ⊆ _), convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, convex_measure_eq_of_measurable_lem_96 X h_step_hyp_18912,
    convex_measure_eq_of_measurable_lem_96 X h_step_hyp_16080]
  set R := P.CoreArithmeticNs918 ∩ {ω | γ ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 0 t ω} ∪ P.IsAbsSumExistsPred4
  set K := P.absDef_52 (MatrixLinearNs2330 (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨prod_prop_lem, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [sum_eq_lem_2156 t ω, hγ.out]
    · linarith [(prod_prop_lem β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.CoreArithmeticNs918 := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.measurable_eq_lem_228 (measurable_abs_le_lem_32 (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := convexMeasureDef_662 j κ) hdisj hK
  have h2 := measureReal_mono (μ := convexMeasureDef_662 j κ) hsub
  linarith
end h_step_hyp_5040

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
