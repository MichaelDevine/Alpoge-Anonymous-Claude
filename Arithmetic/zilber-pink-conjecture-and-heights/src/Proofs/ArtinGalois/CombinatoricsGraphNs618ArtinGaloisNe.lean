module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic60
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2788
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_122 (w : CombinatoricsGraphNs232 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (X x) = w.zmodDef_188 1 (X x) (fun o => (u : 𝓞 L) * w.artinGaloisDef_1058 1 (X y) o) ∧
      convex_measure_eq_lem_1760 g⁻¹ (X x) = w.zmodDef_188 1 (X x) (fun o => (-u : 𝓞 L) * w.artinGaloisDef_1058 1 (X y) o) ∧
      ∀ γ, γ ≠ x → convex_measure_eq_lem_1760 g (X γ) = X γ ∧ convex_measure_eq_lem_1760 g⁻¹ (X γ) = X γ := by
  let Z : towerBound → (∀ γ : {γ // γ ≠ x}, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) := fun o γ => X γ o
  have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X x) Z) := convex_measure_eq_lem_4042 hX (Equiv.piSplitAt x fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ))
  obtain ⟨h_step_hyp_31624, -, hind⟩ := convex_measure_iff_lem_102.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) → convexMeasureDef_696 w.D (AlgebraicNumbers x) ≃ convexMeasureDef_696 w.D (AlgebraicNumbers x) := fun z =>
    Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers x) ((u : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := combinatorics_graph_eq_lem_4516 h_step_hyp_31624 hind e
  have hinv : ∀ o, (g⁻¹ : convexMeasureDef_312).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers x) ((u : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [convex_measure_eq_lem_1760, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [convex_measure_eq_lem_1760, Function.comp, Z] using this
    show X x ((g⁻¹ : convexMeasureDef_312).1.symm o) = X x o + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers x) ((-u : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← ideal_iff_lem_4, ← ideal_iff_lem_4, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : convexMeasureDef_312).1.symm o) = X γ o
    rw [hinv]
    simpa [convex_measure_eq_lem_1760, Function.comp, Z] using this.symm

theorem matrix_linear_exists_lem_1284 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
    (X X' : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : ∀ γ, MatrixLinearNs1134 (X γ)) (g : convexMeasureDef_312) (hg : ∀ γ, convex_measure_eq_lem_1760 g (X γ) = X' γ) :
    g • Λ.IsConvexMeasureExistsPred2 X = Λ.IsConvexMeasureExistsPred2 X' := by
  show g • core_arithmetic_prop_lem_1546 Finset.univ (fun γ => Λ.part γ (X γ)) = core_arithmetic_prop_lem_1546 Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [abs_eq_lem_178]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem artin_galois_eq_lem_6392 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ : Type} [Fintype κ] {h_step_hyp_33402 : κ → ℕ} [∀ α, NeZero (h_step_hyp_33402 α)]
    (CombinatoricsGraphNs270 : ∀ α, towerBound → convexMeasureDef_696 w.D (h_step_hyp_33402 α)) (hXs : ∀ α, MatrixLinearNs1134 (CombinatoricsGraphNs270 α)) (t : κ → ℝ≥0) (g : convexMeasureDef_312) :
    g • coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (CombinatoricsGraphNs270 α)) t = coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 α))) t := by
  unfold coreArithmeticDef_1216
  rw [abs_eq_lem_178]
  congr 1
  funext α
  have hloc : Loc (artinGaloisDef_854 p (CombinatoricsGraphNs270 α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z)) (hI h)⟩
  rw [smul_comm, convex_measure_eq_lem_5350 g hloc]
  rfl

theorem card_ne_lem_22 (w : CombinatoricsGraphNs232 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : towerBound → convexMeasureDef_696 w.D q}
    {Y : towerBound → convexMeasureDef_696 w.D q'} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (u : ℤ) :
    card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 X (fun o => (u : 𝓞 L) * w.artinGaloisDef_1058 1 Y o)) o ≠ w.artinGaloisDef_1058 1 X o + (u : 𝓞 L) * w.artinGaloisDef_1058 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : MatrixLinearNs1134 X := (convex_measure_iff_lem_102.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) :=
    (convex_measure_iff_lem_102.1 hXY).2.2.mono (core_arithmetic_eq_lem_17244 X) (fun a b h => by simp only [h])
  have hB : ∀ o, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) ((u : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, artin_galois_eq_lem_6138, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem card_ncard_le_lem_8 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) (f : towerBound → PrimeZmodPrimeStruct p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ artinGaloisDef_310 p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → PrimeZmodPrimeStruct p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (PrimeZmodPrimeStruct p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = artinGaloisDef_310 p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2788
