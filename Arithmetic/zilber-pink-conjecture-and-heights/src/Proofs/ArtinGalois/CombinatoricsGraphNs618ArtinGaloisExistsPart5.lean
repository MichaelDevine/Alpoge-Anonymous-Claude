module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart5
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)

def IsArtinGaloisExistsPred428 (θ : h_step_hyp_44734) : convexMeasureDef_696 w.D (AlgebraicNumbers (.inr MatrixLinearNs2022.j)) :=
  open Classical in if h : ∃ o, MatrixLinearNs2022.T₁ o = θ then MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j) h.choose else 0

theorem artin_galois_exists_lem_124 (o : towerBound) : IsArtinGaloisExistsPred428 MatrixLinearNs2022 (MatrixLinearNs2022.T₁ o) = MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j) o := by
  have h : ∃ o', MatrixLinearNs2022.T₁ o' = MatrixLinearNs2022.T₁ o := ⟨o, rfl⟩
  unfold IsArtinGaloisExistsPred428
  rw [dif_pos h]
  exact MatrixLinearNs2022.prop_fld_922 MatrixLinearNs2022.j _ _ h.choose_spec

def artinGaloisDef_1134 (v : ℤ) (θ : h_step_hyp_47426 × h_step_hyp_44734) : convexMeasureDef_696 w.D N :=
  zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N ((v : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (IsArtinGaloisExistsPred428 MatrixLinearNs2022 θ.2))

theorem poly_sum_mem_lem_2 (v : ℤ) : zmodDef_102 MatrixLinearNs2022 v = fun o => MatrixLinearNs2022.X o + artinGaloisDef_1134 MatrixLinearNs2022 v (MatrixLinearNs2022.T₀ o, MatrixLinearNs2022.T₁ o) := by
  funext o
  simp only [zmodDef_102, CombinatoricsGraphNs232.zmodDef_188, coreArithmeticDef_818, artinGaloisDef_1134, CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_exists_lem_124]

theorem convex_measure_eq_lem_2300 (v : ℤ) : MatrixLinearNs1134 (zmodDef_102 MatrixLinearNs2022 v) := by
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 MatrixLinearNs2022.X fun o => (MatrixLinearNs2022.T₀ o, MatrixLinearNs2022.T₁ o)) := MatrixLinearNs2022.deriv_norm_eventually_lem
  rw [poly_sum_mem_lem_2]
  exact (h.matrix_linear_eq_lem_2346 (artinGaloisDef_1134 MatrixLinearNs2022 v)).computable_eq_lem_10

theorem convex_measure_le_lem_2604 {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (core_arithmetic_eq_lem_15176 : |v| ≤ (k : ℤ) + 2) (x : convexMeasureDef_696 D q) :
    coreArithmeticDef_548 b ((v : O) * core_arithmetic_iff_lem_206 b x) ≤ (k + 2) * q := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * core_arithmetic_iff_lem_206 b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, core_arithmetic_iff_lem_206, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact core_arithmetic_eq_lem_15176
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem card_ne_of_abs_lem_2 (v : ℤ) {k : ℕ} (core_arithmetic_eq_lem_15176 : |v| ≤ (k : ℤ) + 2) :
    card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (zmodDef_102 MatrixLinearNs2022 v) o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℕ)) : ℝ) / N := by
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 MatrixLinearNs2022.X fun o => (MatrixLinearNs2022.T₀ o, MatrixLinearNs2022.T₁ o)) := MatrixLinearNs2022.deriv_norm_eventually_lem
  have hi : Indep MatrixLinearNs2022.X fun o => (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o := by
    refine ConvexMeasureNs72.convex_measure_eq_lem_5114 h.mvpoly_poly_val_le_lem fun o o' h_supp_eq_hyp_58 => ?_
    have h1 : MatrixLinearNs2022.T₁ o = MatrixLinearNs2022.T₁ o' := congrArg Prod.snd h_supp_eq_hyp_58
    have h2 := MatrixLinearNs2022.prop_fld_922 MatrixLinearNs2022.j o o' h1
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h2]
  exact card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) h.computable_eq_lem_10 hi fun o => convex_measure_le_lem_2604 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v core_arithmetic_eq_lem_15176 _

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
