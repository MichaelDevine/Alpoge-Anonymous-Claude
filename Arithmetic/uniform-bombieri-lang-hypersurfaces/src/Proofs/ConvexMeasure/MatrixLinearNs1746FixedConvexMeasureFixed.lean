module

public import Proofs.ConvexMeasure.MatrixLinearNs1746PrimeSumEq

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
theorem ConvexMeasureFixedNs.convex_measure_eq_lem_2 {E F : Set Ω} (hE : ConvexMeasureFixedNs C g E) (hF : ConvexMeasureFixedNs C g F) : ConvexMeasureFixedNs C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.measurable_eq_fld E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem {E F : Set Ω} (hE : ConvexMeasureFixedNs C g E) (hF : ConvexMeasureFixedNs C g F) : ConvexMeasureFixedNs C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.measurable_eq_fld_2 E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem ConvexMeasureFixedNs.convex_measure_eq_lem_38 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ConvexMeasureFixedNs C g (E β)) : ConvexMeasureFixedNs C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.prop_fld_1436, g.map_top]⟩ (fun _ a _ b => a.convex_measure_eq_lem_2 b)
    fun β _ => h β
theorem ConvexMeasureFixedNs.convex_measure_prop_of_measurable_lem_2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ConvexMeasureFixedNs C g (E β)) : ConvexMeasureFixedNs C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.measurable_le_lem_26, g.map_bot]⟩ (fun _ a _ b => a.convex_measure_prop_of_measurable_lem b)
    fun β _ => h β
end Fixed

section h_step_hyp_5040
variable {B : Type} [Fintype B] [DecidableEq B]
theorem convex_measure_eq_lem_6872 (β : B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 (Pi.single β 1) (Pi.single β 1) ω = polynomial_rings_eq_lem_2610 ω β := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [polynomial_rings_eq_lem_2610]
theorem sum_eq_lem_1432 (β : B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem sum_eq_lem_2156 (t : B → ℝ≥0) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 0 t ω = ∑ β, t β * (ω β).2 := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
omit [DecidableEq B] in
theorem prime_sum_exists_lem (s : B → ℝ≥0) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 s 0 ω = ∑ β, s β * (ω β).1 := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122)

theorem artin_galois_eq_lem_5160 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, matrixLinearDef_900 (g S) = matrixLinearDef_900 S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.CoreArithmeticNs16 P) = X.CoreArithmeticNs16 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ConvexMeasureFixedNs X.C g {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := fun s t c h =>
    ⟨measurable_abs_le_lem_20 s t c, by rw [← X.matrix_lt_lem_96, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ConvexMeasureFixedNs X.C g {ω | c ≤ polynomial_rings_eq_lem_2610 ω β} := fun β c => by
    simpa only [convex_measure_eq_lem_6872] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, ConvexMeasureFixedNs X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [sum_eq_lem_1432] using level 0 (Pi.single β 1) 0 zero_le
  have sum : ConvexMeasureFixedNs X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sum_eq_lem_2156] using level 0 1 P.N zero_le
  have M : ConvexMeasureFixedNs X.C g P.CoreArithmeticNs918 := by
    rw [ConvexMeasureNs1122.CoreArithmeticNs918, Set.ofPred_forall]
    exact .convex_measure_eq_lem_38 fun β => (v β P.A).convex_measure_eq_lem_2 (x β)
  have out : ConvexMeasureFixedNs X.C g {ω | ∃ β, P.A + P.Δ ≤ polynomial_rings_eq_lem_2610 ω β} := by
    rw [Set.ofPred_exists]
    exact .convex_measure_prop_of_measurable_lem_2 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.convex_measure_eq_lem_2 (out.convex_measure_prop_of_measurable_lem sum)).2⟩

theorem convex_measure_eq_of_measurable_lem_96 {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) : matrixLinearDef_900 (X.C.cell E) = (convexMeasureDef_662 j κ).real E := by
  rw [← X.law]
  exact X.C.measurable_eq_fld_4 E hE

theorem abs_le_lem_2256 (s t : B → ℝ≥0) (c : ℝ) :
    matrixLinearDef_900 (X.M P ⊓ X.Y 0 s t c ⊔ X.CoreArithmeticNs16 P) = (convexMeasureDef_662 j κ).real (P.CoreArithmeticNs918 ∩ {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} ∪ P.IsAbsSumExistsPred4) := by
  have inter := P.measurable_eq_lem_112.inter (measurable_abs_le_lem_20 s t c)
  rw [← convex_measure_eq_of_measurable_lem_96 X (inter.union P.measurable_eq_lem_64), X.C.measurable_eq_fld_2 _ _ inter P.measurable_eq_lem_64,
    X.C.measurable_eq_fld _ _ P.measurable_eq_lem_112 (measurable_abs_le_lem_20 s t c), X.matrix_lt_lem_96]
  rfl

theorem abs_le_lem_236 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    matrixLinearDef_900 (X.M P ⊓ X.Y z s t c ⊔ X.CoreArithmeticNs16 P) = (convexMeasureDef_662 j κ).real (P.CoreArithmeticNs918 ∩ {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} ∪ P.IsAbsSumExistsPred4) := by
  obtain ⟨g, len, hg, hM, hO⟩ := artin_galois_eq_lem_5160 X P z
  rw [← abs_le_lem_2256 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.CoreArithmeticNs16 P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem sum_le_lem_1348 {ω : ConvexMeasureSitesNs B} (h : ω ∈ P.CoreArithmeticNs918) (h' : ω ∉ P.IsAbsSumExistsPred4) :
    ω ∈ P.IsAbsLePred50 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem card_le_lem_606 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    matrixLinearDef_900 (X.M P ⊓ X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (T.card * P.A - θ) ⊔ X.CoreArithmeticNs16 P) - matrixLinearDef_900 (X.CoreArithmeticNs16 P) ≤
      (convexMeasureDef_662 j κ).real (P.absDef_52 (MatrixLinearNs2330 (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [abs_le_lem_236, CoreArithmeticNs1034.CoreArithmeticNs16, convex_measure_eq_of_measurable_lem_96 X P.measurable_eq_lem_64, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.IsAbsSumExistsPred4
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := sum_le_lem_1348 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, prime_sum_exists_lem, sum_mem_lem_2068] at hω
  have artin_galois_eq_lem_548 := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [polynomial_rings_eq_lem_2610, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at artin_galois_eq_lem_548
  rw [sum_mem_lem_2068]
  linarith

theorem convex_measure_le_lem_3696 (t : B → ℝ≥0) (γ : ℝ) : matrixLinearDef_900 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.CoreArithmeticNs16 P) - matrixLinearDef_900 (X.CoreArithmeticNs16 P) ≤
    X.convexMeasureDef_642 P - (convexMeasureDef_662 j κ).real (P.absDef_52 (MatrixLinearNs2330 (fun β => t β) (γ - 1) P.N)) := by
  have le : X.CoreArithmeticNs16 P ≤ X.M P :=
    X.C.convex_measure_le_of_measurable_lem_48 P.measurable_eq_lem_64 P.measurable_eq_lem_112 Set.inter_subset_left.eventuallyLE
  have lin_indep_submodule_disjoint_exists_lem : Disjoint (P.CoreArithmeticNs918 ∩ {ω | γ ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 0 t ω} ∪ P.IsAbsSumExistsPred4) (P.absDef_52 (MatrixLinearNs2330 (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, sum_eq_lem_2156] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.CoreArithmeticNs918 ∩ {ω | γ ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 0 t ω} ∪ P.IsAbsSumExistsPred4 ∪ P.absDef_52 (MatrixLinearNs2330 (fun β => t β) (γ - 1) P.N) ⊆ P.CoreArithmeticNs918 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := convexMeasureDef_662 j κ) sub
  rw [measureReal_union lin_indep_submodule_disjoint_exists_lem (P.measurable_eq_lem_228 (measurable_abs_le_lem_32 _ _ _))] at add
  rw [abs_le_lem_236, CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel, inf_eq_right.2 le, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, CoreArithmeticNs1034.M, convex_measure_eq_of_measurable_lem_96 X P.measurable_eq_lem_112]
  linarith
end h_step_hyp_5040

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
