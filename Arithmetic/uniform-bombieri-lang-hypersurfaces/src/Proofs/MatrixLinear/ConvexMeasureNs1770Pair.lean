module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearLe
public import Proofs.PolynomialRings.ConvexMeasureNs1770ConvexMeasureLe
public import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def ConvexMeasureNs860.Pair (S : ConvexMeasureNs860 dep) (Z : S.Ω.Sub Unit) (b : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (InjSurjStruct dep T).Nonempty ∧ Z = S.submoduleCardDef z T θ ∧ b = S.submoduleDef_160 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.submoduleDef_106 ω γ ∧ b = S.submoduleDef_256 ω γ
private theorem matrix_linear_eq_lem_3246 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : ArtinGaloisJoinNs α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [ArtinGaloisJoinNs.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [ArtinGaloisJoinNs.eval, ih, ih', inf]

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (b b' : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))
private theorem submodule_eq_lem_134 : S.submoduleDef_14 t (b ⊔ b') = S.submoduleDef_14 t b ⊔ S.submoduleDef_14 t b' := by
  rw [submoduleDef_14, Submodule.map_sup, submodule_eq_lem_180, submoduleDef_14, submoduleDef_14]
private theorem finrank_submodule_eq_lem_28 : S.submoduleDef_14 t (b ⊓ b') = S.submoduleDef_14 t b ⊓ S.submoduleDef_14 t b' := by
  rw [submoduleDef_14, Submodule.map_inf _ S.h.bas.equivFun.injective, finrank_submodule_eq_lem_6, submoduleDef_14, submoduleDef_14]
private theorem finrank_eq_of_submodule_lem_20 : matrixLinearDef_900 (S.submoduleDef_14 t b) = Module.finrank (CoreArithmeticNs2718 S.p) b * matrixLinearDef_900 (S.abelianHeightsDef_4 t) := by
  rw [submoduleDef_14, finrank_eq_of_submodule_lem_26, LinearEquiv.finrank_map_eq]
private theorem finrank_ncard_abs_lt_lem_2 :
    Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N) = Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem card_lt_lem : 0 < Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittSubspaceNs1048.matrixLinearDef_1512] using S.convex_measure_le_lem_744⟩⟩
private theorem card_le_lem_66 : 0 ≤ finrankSubmoduleDef_6 b b' ∧ finrankSubmoduleDef_6 b b' ≤ Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (CoreArithmeticNs2718 S.p) b' : ℝ) ≤ Module.finrank (CoreArithmeticNs2718 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (CoreArithmeticNs2718 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrank_ncard_abs_lt_lem_2)
  rw [finrankSubmoduleDef_6]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (CoreArithmeticNs2718 S.p) b')]
private theorem finrank_abs_le_of_card_lem {e : ℝ} (total : |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤ e) :
    |finrankSubmoduleDef_6 b b' * matrixLinearDef_900 (S.abelianHeightsDef_4 t) -
      S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 b b' / Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := Nat.cast_pos.2 S.card_lt_lem
  obtain ⟨low, high⟩ := S.card_le_lem_66 b b'
  have factor : finrankSubmoduleDef_6 b b' * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 b b' / Fintype.card (MatrixLinearNs1568 S.p dep S.P.N)) =
      finrankSubmoduleDef_6 b b' / Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) *
        (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P) := by
    field_simp
  rw [S.finrank_ncard_abs_lt_lem_2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end ConvexMeasureNs860

theorem ConvexMeasureNs860.matrix_linear_eq_of_submodule_lem_34 (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) {α : Type}
    (b : α → Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) (x y : ArtinGaloisJoinNs α) :
    ConvexMeasureNs2062.rel (x.eval fun a => S.submoduleDef_14 t (b a)) (y.eval fun a => S.submoduleDef_14 t (b a)) =
      finrankSubmoduleDef_6 (x.eval b) (y.eval b) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) := by
  rw [matrix_linear_eq_lem_3246 (S.submodule_eq_lem_134 t) (S.finrank_submodule_eq_lem_28 t), matrix_linear_eq_lem_3246 (S.submodule_eq_lem_134 t) (S.finrank_submodule_eq_lem_28 t), ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ← S.submodule_eq_lem_134,
    convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, S.finrank_eq_of_submodule_lem_20, S.finrank_eq_of_submodule_lem_20, finrankSubmoduleDef_6, sub_mul]

private theorem SchemesCurvesNs866.core_arithmetic_eq_lem_264 {Q Q' : ConvexMeasureNs860 dep → ℝ → Prop} (h : SchemesCurvesNs866 dep Q) (h' : SchemesCurvesNs866 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    SchemesCurvesNs866 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', h_step_hyp_47722, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ h_step_hyp_47722, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem ConvexMeasureNs860.matrix_linear_le_lem_866 (S : ConvexMeasureNs860 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.convexMeasureDef_642 S.P ≤ C' * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  gcongr
  exacts [S.convex_measure_lt_lem_122.le, S.ok.ε_pos.le]

private theorem matrix_linear_le_lem_1960 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.CoreArithmeticNs16 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t Z) (S.submoduleDef_14 t b) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (matrix_linear_le_lem_216 dep C₀).core_arithmetic_eq_lem_264 (matrix_linear_exists_lem_1208 dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.matrix_linear_le_lem_866 le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.matrix_linear_le_lem_866 le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.matrix_linear_le_lem_196 z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.matrix_linear_le_lem_1924 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem finrank_abs_le_lem_20 (dep : ι → ℕ) : SchemesCurvesNs866 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : ArtinGaloisJoinNs α),
    (x.CoreArithmeticNs186 fun a => S.Pair (Z a) (b a)) → (y.CoreArithmeticNs186 fun a => S.Pair (Z a) (b a)) →
    |ConvexMeasureNs2062.rel (x.eval Z) (y.eval Z) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 (x.eval b) (y.eval b) /
      Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))| ≤ C * (absDef_456 x + absDef_456 y) * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := prod_eq_zero_of_coeff_lem dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((matrix_linear_le_lem_1960 dep C₀).core_arithmetic_eq_lem_264 (abs_le_lem_2124 dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.matrix_linear_le_lem_866 le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.matrix_linear_le_lem_866 le)).core_arithmetic_eq_lem_264 (matrix_linear_eq_lem_60 dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.matrix_linear_le_lem_866 le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.matrix_linear_le_lem_866 le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.matrix_linear_le_lem_866 le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨IsCardAbsSumLePred2, core_arithmetic_le_lem_5164⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have IsCombinatoricsGraphIffPred16 := abs_le_lem_294 (f := S.submoduleDef_226 t) (b := fun a => S.submoduleDef_14 t (b a)) (fun Z _ => S.convex_measure_eq_lem_7276 t Z) (core_arithmetic_le_lem_5164 t ht)
    (hx.mono fun a => IsCardAbsSumLePred2 t ht _ _) (hy.mono fun a => IsCardAbsSumLePred2 t ht _ _)
  have lin_indep_submodule_eq_of_finrank_lem_6 := S.finrank_abs_le_of_card_lem t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := (abs_nonneg _).trans lin_indep_submodule_eq_of_finrank_lem_6
  have size : (1 : ℝ) ≤ absDef_456 x + absDef_456 y := by exact_mod_cast (abs_exists_lem_324 x).trans (Nat.le_add_right ..)
  rw [S.matrix_linear_eq_of_submodule_lem_34] at IsCombinatoricsGraphIffPred16
  calc _ ≤ _ := abs_sub_le _ (finrankSubmoduleDef_6 (x.eval b) (y.eval b) * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) _
    _ ≤ 5 * (absDef_456 x + absDef_456 y) * (C * S.P.ε * S.X.convexMeasureDef_642 S.P) + (absDef_456 x + absDef_456 y) * (C * S.P.ε * S.X.convexMeasureDef_642 S.P) :=
      add_le_add IsCombinatoricsGraphIffPred16 (lin_indep_submodule_eq_of_finrank_lem_6.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
