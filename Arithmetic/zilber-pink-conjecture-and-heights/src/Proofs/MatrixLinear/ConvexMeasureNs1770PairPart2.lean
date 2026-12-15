module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456Part2
public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearLePart2
public import Proofs.PolynomialRings.ConvexMeasureNs1770ConvexMeasureLePart2
public import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.MatrixLinear.MatrixLinearNs1746MatrixDetNePart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def ConvexMeasureNs860.Pair (S : ConvexMeasureNs860 dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (InjSurjStruct dep T).Nonempty ∧ Z = S.submoduleCardDef z T θ ∧ b = S.submoduleDef_160 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.submoduleDef_106 ω γ ∧ b = S.submoduleDef_256 ω γ
private theorem matrix_linear_eq_lem_3246 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : ArtinGaloisJoinNs α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [ArtinGaloisJoinNs.eval, *]

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)
  (b b' : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))
private theorem submodule_eq_lem_134 : S.submoduleDef_14 t (b ⊔ b') = S.submoduleDef_14 t b ⊔ S.submoduleDef_14 t b' := by
  simp only [submoduleDef_14, Submodule.map_sup, submodule_eq_lem_180]
private theorem finrank_submodule_eq_lem_28 : S.submoduleDef_14 t (b ⊓ b') = S.submoduleDef_14 t b ⊓ S.submoduleDef_14 t b' := by
  simp only [submoduleDef_14, Submodule.map_inf _ S.h.bas.equivFun.injective, finrank_submodule_eq_lem_6]
private theorem card_lt_lem : 0 < Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := by
  have := S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134
  rw [S.ok.abelian_heights_eq_lem_1160] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [WittSubspaceNs1048.matrixLinearDef_1512, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem card_le_lem_66 : 0 ≤ finrankSubmoduleDef_6 b b' ∧ finrankSubmoduleDef_6 b b' ≤ Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (CoreArithmeticNs2718 S.p) b' : ℝ) ≤ Module.finrank (CoreArithmeticNs2718 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (CoreArithmeticNs2718 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold finrankSubmoduleDef_6; linarith [(Module.finrank (CoreArithmeticNs2718 S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem finrank_abs_le_of_card_lem {e : ℝ}
    (total : |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤ e) :
    |finrankSubmoduleDef_6 b b' * matrixLinearDef_900 (S.abelianHeightsDef_4 t) -
      S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 b b' /
        Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := card_le_lem_66 S b b'
  have hn : (0 : ℝ) < Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := by exact_mod_cast card_lt_lem S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : finrankSubmoduleDef_6 b b' * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 b b' / Fintype.card (MatrixLinearNs1568 S.p dep S.P.N)) =
      finrankSubmoduleDef_6 b b' / Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) *
        (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end ConvexMeasureNs860

theorem ConvexMeasureNs860.matrix_linear_eq_of_submodule_lem_34 (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) {α : Type}
    (b : α → Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) (x y : ArtinGaloisJoinNs α) :
    ConvexMeasureNs2062.rel (x.eval fun a => S.submoduleDef_14 t (b a)) (y.eval fun a => S.submoduleDef_14 t (b a)) =
      finrankSubmoduleDef_6 (x.eval b) (y.eval b) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) := by
  rw [matrix_linear_eq_lem_3246 (ConvexMeasureNs860.submodule_eq_lem_134 S t) (ConvexMeasureNs860.finrank_submodule_eq_lem_28 S t), matrix_linear_eq_lem_3246 (ConvexMeasureNs860.submodule_eq_lem_134 S t) (ConvexMeasureNs860.finrank_submodule_eq_lem_28 S t),
    ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ← ConvexMeasureNs860.submodule_eq_lem_134]
  show matrixLinearDef_900 _ - matrixLinearDef_900 _ = _
  rw [MatrixLinearNs1746.finrank_eq_of_submodule_lem_20 S t, MatrixLinearNs1746.finrank_eq_of_submodule_lem_20 S t, finrankSubmoduleDef_6, sub_mul]

private theorem SchemesCurvesNs866.core_arithmetic_eq_lem_264 {Q Q' : ConvexMeasureNs860 dep → ℝ → Prop} (h : SchemesCurvesNs866 dep Q) (h' : SchemesCurvesNs866 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    SchemesCurvesNs866 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem ConvexMeasureNs860.matrix_linear_le_lem_866 (S : ConvexMeasureNs860 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.convexMeasureDef_642 S.P ≤ C' * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  gcongr
  exacts [S.convex_measure_lt_lem_122.le, S.ok.ε_pos.le]

private theorem matrix_linear_le_lem_1960 (dep : ι → ℕ) (C₀ : ℝ) :
    SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.CoreArithmeticNs16 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t Z) (S.submoduleDef_14 t b) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (matrix_linear_le_lem_216 dep C₀).core_arithmetic_eq_lem_264 (matrix_linear_exists_lem_1208 dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.matrix_linear_le_lem_866 h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.matrix_linear_le_lem_866 h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem finrank_abs_le_lem_20 (dep : ι → ℕ) :
    SchemesCurvesNs866 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : ArtinGaloisJoinNs α),
    (x.CoreArithmeticNs186 fun a => S.Pair (Z a) (b a)) → (y.CoreArithmeticNs186 fun a => S.Pair (Z a) (b a)) →
    |ConvexMeasureNs2062.rel (x.eval Z) (y.eval Z) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 (x.eval b) (y.eval b) /
      Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))| ≤
        C * (absDef_456 x + absDef_456 y) * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := prod_eq_zero_of_coeff_lem dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, sum_ne_zero_of_abs_lem⟩ := matrix_linear_le_lem_1960 dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, submoduleDef_226⟩ := abs_le_lem_2124 dep C₀
  obtain ⟨C₃, ε₃, -, h_lt_hyp_1234, tot⟩ := matrix_linear_eq_lem_60 dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ h_lt_hyp_1234)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.matrix_linear_le_lem_866 (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.matrix_linear_le_lem_866 ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.matrix_linear_le_lem_866 ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (sum_ne_zero_of_abs_lem S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := abs_le_lem_294 (O := S.X.CoreArithmeticNs16 S.P) (M := S.X.M S.P) (c := matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))
    (fun A _ h => S.convex_measure_eq_lem_7276 t A h) (fun A h₁ h₂ => (submoduleDef_226 S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [ConvexMeasureNs860.matrix_linear_eq_of_submodule_lem_34] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have matrix_linear_exists_lem_470 := ConvexMeasureNs860.finrank_abs_le_of_card_lem S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ absDef_456 x + absDef_456 y := by exact_mod_cast (abs_exists_lem_324 x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (ConvexMeasureNs2062.rel (x.eval Z) (y.eval Z)) (finrankSubmoduleDef_6 (x.eval b) (y.eval b) * matrixLinearDef_900 (S.abelianHeightsDef_4 t))
    (S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 (x.eval b) (y.eval b) /
      Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
