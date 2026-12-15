module
public import Proofs.CoreArithmetic.MatrixLinearNs1650ZmodZmod26
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSites
import Proofs.MatrixLinear.ConvexMeasureNs688CombinatoricsGraphNs350
import Proofs.ConvexMeasure.ConvexMeasureNs688ConvexMeasureEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart13

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime]

theorem MatrixLinearNs722.combinatorics_graph_eventually_of_inj_lem_2 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} (h : MatrixLinearNs722 m κ ζ) (g : MatrixLinearNs806 p m) :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (submoduleAbsZmodDef g 0)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + MatrixLinearNs370.matrix_linear_exists_lem g 1})) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, norm_integral_eq_of_measurable_lem (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1}) ⊞₂ ζ (submoduleAbsZmodDef g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨ConvexMeasureNs688.matrix_linear_le_lem_1598 g h, ConvexMeasureNs688.matrix_linear_le_lem_1490 g h, ConvexMeasureNs688.matrix_linear_eq_lem_8358 g h⟩

variable {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p)
include hU hI

theorem WittSubspaceNs1120.core_arithmetic_prop_of_zmod_lem_52 {X Y : towerBound → ZMod (p ^ (m + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (s : ZMod p) :
    let x := S.G (artinGaloisDef_1432 U) (m + 1) (m + 1)
    let y := S.G (artinGaloisDef_1432 U) (m + 1) m
    let h := submoduleDef p (primeDef_168 p) (zmodZmodDef_26 x y X Y)
    let h' := submoduleDef p (primeDef_168 p) (zmodZmodDef_190 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = CoreArithmeticNs176.mid h h' →
      (8 * m + 5) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_120 ξ (linear_recurrence_le_lem p s)) (zmodZmodDef_252 x y X Y s) := by
  intro x y h h' ξ hξ
  refine ConvexMeasureNs688.convex_measure_le_lem_1096 hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := ConvexMeasureNs688.convex_measure_le_lem_2878 S hE ((measurable_subset_lem (sub.trans hI)).smul _) (convex_measure_eq_of_measurable_lem_10 hU.measurableSet hI)
    (ConvexMeasureNs688.convex_measure_le_lem_3194 sub)
  rw [← (ConvexMeasureNs688.zmod_le_lem_4 hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, ConvexMeasureNs688.core_arithmetic_le_lem_5748 first second]

omit hU hI in
private theorem WittSubspaceNs1120.core_arithmetic_eq_lem_14640 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) :
    S.IsMatrixLinearExistsPred624 γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι a) := by
  rw [← matrix_linear_eq_lem_1652, S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 hγ ha le_rfl]

omit hU hI in
private theorem WittSubspaceNs1120.core_arithmetic_eq_lem_22474 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.IsMatrixLinearExistsPred624 γ lam ι (prod_eq_lem_8 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) ⊞₂ S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_306 _ _), S.matrix_linear_exists_lem_846 hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), WittSubspaceNs1120.deriv_norm_eq_zero_of_supp_lem, core_arithmetic_eq_lem_11726]
  rfl

omit hU hI in
private theorem WittSubspaceNs1120.core_arithmetic_eq_of_zmod_lem_84 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.IsMatrixLinearExistsPred624 γ lam ι (submoduleAbsZmodDef g s) = S.G γ (m + 1) (m + 1) (fun ω => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0) ω + s * polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1) ω) ⊞₂
      S.G γ (m + 1) m (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) ∧
    S.IsMatrixLinearExistsPred624 γ lam ι (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0) ω + s * polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := matrix_linear_ne_zero_lem_734 g s
  have form : polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1) = fun ω => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0) ω + s * polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1) ω := by
    rw [polynomial_rings_iff_lem_218, zmod_eq_lem_1160, norm_eq_lem_112]
  exact ⟨by rw [diag, S.core_arithmetic_eq_lem_22474 hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.core_arithmetic_eq_lem_14640 hγ lam ι ⟨g', e₀⟩, form]⟩

theorem WittSubspaceNs1120.ArtinGaloisStruct12 {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (g : MatrixLinearNs806 p m) :
    let ζ := S.IsMatrixLinearExistsPred624 (m := m) (artinGaloisDef_1432 U) lam ι
    submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1}))) =
      submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (submoduleAbsZmodDef g 0)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + MatrixLinearNs370.matrix_linear_exists_lem g 1})) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1}))) ∧
    ∀ s : ZMod p,
      convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1}))) (linear_recurrence_le_lem p s) =
        ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1}) ⊞₂ ζ (submoduleAbsZmodDef g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.matrix_linear_prop_lem_918 (m := m) (ι := ι) ok).combinatorics_graph_eventually_of_inj_lem_2 g
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1))) :=
    (matrix_linear_eq_of_zmod_lem_106 g 2).comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv _))
  have test := S.core_arithmetic_prop_of_zmod_lem_52 hU hI hE
  have one := S.core_arithmetic_eq_of_zmod_lem_84 ok.pf lam ι g 1
  have zero := (S.core_arithmetic_eq_of_zmod_lem_84 ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})) =
      ConvexMeasureNs688.zmodZmodDef_140 S (artinGaloisDef_1432 U) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) := by
    simp only [ζ, S.core_arithmetic_eq_lem_14640 ok.pf lam ι (zmod_iff_lem_54 g _), one.1, ConvexMeasureNs688.zmodZmodDef_140, zmodZmodDef_26]
  have eB : primeDef_210 (ζ (submoduleAbsZmodDef g 0)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + MatrixLinearNs370.matrix_linear_exists_lem g 1})) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})) =
      ConvexMeasureNs688.zmodZmodDef_114 S (artinGaloisDef_1432 U) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) := by
    simp only [ζ, S.core_arithmetic_eq_lem_14640 ok.pf lam ι (zmod_iff_lem_54 g _), one.2, zero, ConvexMeasureNs688.zmodZmodDef_114, zmodZmodDef_190]
  have coreArithmeticDef_2818 : ∀ s : ZMod p, ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1}) ⊞₂ ζ (submoduleAbsZmodDef g s.val) =
      ConvexMeasureNs688.zmodDef_286 S (artinGaloisDef_1432 U) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) s := fun s => by
    simp only [ζ, submodule_ne_zero_lem_16, S.core_arithmetic_eq_lem_22474 ok.pf lam ι g le_rfl, (S.core_arithmetic_eq_of_zmod_lem_84 ok.pf lam ι g _).1, ConvexMeasureNs688.zmodDef_286, zmodZmodDef_252]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : CurveReduction p W.M} (s : ZMod p), norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ (8 * m + 5) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) →
      (8 * m + 5) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤
        tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (ConvexMeasureNs688.zmodDef_286 S (artinGaloisDef_1432 U) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) s) →
      ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s) = ConvexMeasureNs688.zmodDef_286 S (artinGaloisDef_1432 U) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 0)) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g 1)) s := fun s short le =>
    ConvexMeasureNs688.abs_le_lem_1556 (by rwa [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080, ConvexMeasureNs688.zmod_eq_lem_386 S hE ok.pf]) (by rwa [ConvexMeasureNs688.zmod_eq_lem_386 S hE ok.pf])
  refine ⟨ConvexMeasureNs688.core_arithmetic_eq_lem_14750 first second ?_, fun s => ?_⟩
  · rw [← ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ (linear_recurrence_le_lem p (0 : ZMod p)),
      fib 0 (ConvexMeasureNs688.core_arithmetic_le_lem_3078 first second) (test 0 _ (.inr (.inr rfl))), ConvexMeasureNs688.zmod_eq_lem_386 S hE ok.pf]
  · rw [coreArithmeticDef_2818, ← convex_measure_eq_lem_6696, fib s first (test s _ (.inl rfl))]

end PlacedTensorLiouville.MatrixLinearNs1650
