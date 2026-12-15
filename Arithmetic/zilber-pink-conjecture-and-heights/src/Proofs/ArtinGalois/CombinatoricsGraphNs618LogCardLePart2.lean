module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs2446
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_le_of_inj_lem_2 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
    (hX : MatrixLinearNs1134 (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    norm_integral_eq_of_measurable_lem (artinGaloisDef_440 w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  let r : (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) →+ (∀ α : κ, convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : MatrixLinearNs1134 fun o (α : κ) => X (pos α) o := hX.comp (convex_measure_prop_of_surj_lem_8 r hr)
  have hI : CombinatoricsGraphNs454 fun α => X (pos α) := (convex_measure_iff_lem_316.mp hU).2
  have hC : CombinatoricsGraphNs454 fun α => artinGaloisDef_854 p (X (pos α)) :=
    core_arithmetic_eq_lem_23552 hI (fun _ x => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))
  have hKP : ∃ a : PrimeZmodPrimeStruct p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : norm_integral_eq_of_measurable_lem (artinGaloisDef_440 w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (artinGaloisDef_854 p (X (pos α))) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_lem_2882 (w.A.res p.1.P) hKP hC hC.1 t t
  have coeff_ne_zero_of_val_lem : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := prime_mem_lem_20 p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ coeff_ne_zero_of_val_lem
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (artinGaloisDef_854 p (X (pos α))) ≤ q := by
    intro α
    let Y : towerBound → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))
    have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (artinGaloisDef_854 p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (log_card_sum_le_lem_82 hY h_eq_hyp_9734).trans (AnalyticZeroFree.log_card_sum_le_lem_20 hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (artinGaloisDef_854 p (X (pos α))) := log_le_lem_1278 _
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t α := (t α).2
  have core_arithmetic_eq_lem_1284 : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have h_ne_hyp_304 : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (artinGaloisDef_854 p (X (pos α))) ≤ 1 * H (artinGaloisDef_854 p (X (pos α))) :=
        mul_le_mul_of_nonneg_right h_ne_hyp_304 h0
    _ ≤ q := by rw [one_mul]; exact hH α

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs2446
