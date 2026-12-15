module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem InjZmodPrimeStruct (w : CombinatoricsGraphNs232 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : towerBound → ZMod ((P : ℕ) ^ n))
      (Q : towerBound → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → convexMeasureDef_696 w.D q),
      Function.Injective dec ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Q) ∧
        w.ConvexMeasureNs1418 P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.artinGaloisDef_1058 β X) ∧
        card_abs_prod_le_lem (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let combinatoricsGraphDef_120 : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have h_det_hyp_82 : MatrixLinearNs1134 (fun o (_ : Unit) => X o) := convex_measure_eq_lem_4042 hX (combinatoricsGraphDef_120 _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, h_step_hyp_26672, hU, -, hpr⟩ :=
    zmod_exists_lem_30 w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) h_det_hyp_82 (measurable_abs_eq_lem_2 ())
      (convex_measure_eq_lem_6748 h_det_hyp_82.1) hP (n := n) (fun _ => hm)
  have hUp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E ()) (Q ())) := by
    exact convex_measure_eq_lem_4042 hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨convex_measure_eq_lem_6298 hUp, le_trans (convex_measure_iff_lem_124 ?_) (hpr ())⟩,
    hpr ()⟩
  intro o coeff_ne_zero_of_val_lem heq
  apply coeff_ne_zero_of_val_lem
  show E () o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))
  rw [heq, h_step_hyp_26672]

theorem artin_galois_eq_of_inj_lem_62 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (h_exists_hyp_268 : Function.Injective dec)
    (E : towerBound → Γ) (Q : towerBound → Θ) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun o => dec (E o, Q o)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q) := by
  refine convex_measure_eq_lem_5488 (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact h_exists_hyp_268 h

theorem CombinatoricsGraphNs232.artin_galois_eq_of_prime_zmod_lem_50 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Δ : Type} {Z : towerBound → Δ}
    (h_step_hyp_30520 : Indep E Z) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 E Z)) (w.combinatoricsGraphDef_32.cone_2 P n a E) = AnalyticZeroFree.Cone.mass_2 P n a :=
  w.combinatoricsGraphDef_32.artin_galois_eq_of_prime_zmod_lem_50 P hP ha hE h_step_hyp_30520

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_zmod_le_of_prime_lem (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e ∧
      |tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤
        (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 hP
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have hτ := sc.core_arithmetic_lt_lem_244
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_le_hyp_84 : sc.lo ≤ P := (sc.computable_exists_lem_38 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 h_step_hyp_49020) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have prod_prop_lem := J.hat
  have h_step_hyp_32994 : sc.Y ^ sc.n ≤ sc.τ * q := by
    have h_step_hyp_48100 : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have h_le_hyp_3706 := sc.prop_fld_2020
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have matrix_linear_iff_lem_194 : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, polyPrimeDef_2, dec, hinj, h_le_hyp_1350, h_ideal_hyp_78, h_step_hyp_37514⟩ := InjZmodPrimeStruct w (β := β) hSp hX matrix_linear_iff_lem_194
  have h_le_hyp_8702 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨h_ideal_hyp_78.1, le_trans h_ideal_hyp_78.2 h_le_hyp_8702⟩), ?_⟩
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  have h_step_hyp_10636 : Indep E polyPrimeDef_2 := (convex_measure_iff_lem_102.mp h_le_hyp_1350).2.2
  have h_step_hyp_8962 := w.artin_galois_eq_of_prime_zmod_lem_50 P h_step_hyp_8564 J.convex_measure_eq_lem_2594 (convex_measure_eq_lem_6298 h_le_hyp_1350) h_step_hyp_10636
  rw [convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P J.convex_measure_eq_lem_2594.1 J.supp h_le_hyp_84, ← artin_galois_eq_of_inj_lem_62 (w.A.res P) dec hinj E polyPrimeDef_2] at h_step_hyp_8962
  have h_step_hyp_18210 : Loc (fun o => dec (E o, polyPrimeDef_2 o)) := h_le_hyp_1350.1.comp dec
  have hcard : Real.log (Fintype.card (convexMeasureDef_696 w.D q)) ≤ sc.T := by
    rw [w.card_le_lem_32]; push_cast; rw [Real.log_pow]; exact J.log_le_fld_12
  have h_step_hyp_17010 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ val_fld_2864]; nlinarith
  have h_step_hyp_51420 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_hyp_17010 4
  have h_le_hyp_7740 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have h_ne_zero_hyp_1272 := convex_measure_le_of_log_card_lem_4 (w.A.res P) hX.1 h_step_hyp_18210 h_step_hyp_37514 h_le_hyp_7740 hcard
  have matrix_eq_lem_1888 := convex_measure_le_lem_2466 hT he he1 (by positivity) (le_trans h_le_hyp_8702 h_le_hyp_3706)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.combinatoricsGraphDef_32.cone_2 P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at h_step_hyp_8962
  have hnc : norm_integral_eq_of_measurable_lem (c) ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have h_eq_hyp_6180 := dist_triangle (c) (w.zmodZmodDef P (J.Y X)) 0
    have h_eq_hyp_8490 : dist (c) (w.zmodZmodDef P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨h_ideal_hyp_78.1, le_trans h_ideal_hyp_78.2 h_le_hyp_8702⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := (w.artin_galois_eq_lem_10470 hSp (J.Y X)).2
    have hr' : dist (w.zmodZmodDef P (J.Y X)) 0 = norm_integral_eq_of_measurable_lem (J.Y X) := hr
    calc norm_integral_eq_of_measurable_lem (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.zmodZmodDef P (J.Y X)) + dist (w.zmodZmodDef P (J.Y X)) 0 := h_eq_hyp_6180
      _ ≤ sc.e + norm_integral_eq_of_measurable_lem (J.Y X) := add_le_add h_eq_hyp_8490 hr'.le
      _ = norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := add_comm _ _
  have habs := PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 (c) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
    (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => dec (E o, polyPrimeDef_2 o))
  rw [convex_measure_eq_lem_500 (c), convex_measure_eq_lem_500 (c), h_step_hyp_8962] at habs
  have hdist : dist (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => dec (E o, polyPrimeDef_2 o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * coreArithmeticDef_620 ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := h_ne_zero_hyp_1272
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have h_step_hyp_12108 : 0 ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by have := convex_measure_eq_zero_lem_728 (J.Y X); linarith
  calc _ ≤ norm_integral_eq_of_measurable_lem (c) * dist (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
        (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => dec (E o, polyPrimeDef_2 o)) := habs
    _ ≤ (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg h_step_hyp_12108

end AnalyticZeroFree.Field.Quantitative
