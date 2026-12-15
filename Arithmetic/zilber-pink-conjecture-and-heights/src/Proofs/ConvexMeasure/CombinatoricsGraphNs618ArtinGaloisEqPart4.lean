module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodNe24
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace MatrixLinearNs1712

theorem artin_galois_eq_lem_6532 {Γ Δ : Type} {Z : towerBound → Γ} {Y : towerBound → Δ} (h : Loc Z) (hY : IsConvexMeasureEqPred184 Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem zmod_exists_lem_12 (q₁ mvpolyPolyMvpolyDef_40 : ℕ) [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] :
    ∃ (X : towerBound → ZMod q₁) (Y : towerBound → ZMod mvpolyPolyMvpolyDef_40), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) ∧ Loc (mvpoly_poly_eq_lem_28 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := disjoint_exists_lem_62 (ZMod q₁ × ZMod mvpolyPolyMvpolyDef_40) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem matrix_linear_prop_of_zmod_lem_22 {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → ZMod q₁} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (k : ℤ) : MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => k * core_arithmetic_iff_lem_206 Y ω) := by
  obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.mp h
  refine PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eq_lem_600 hX (hXY.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) ?_)
  intro ω ω' he
  simp only [core_arithmetic_iff_lem_206, he]

theorem convex_measure_eq_of_zmod_lem_464 {q₁ mvpolyPolyMvpolyDef_40 : ℕ} {X : towerBound → ZMod q₁} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40} (h : Loc (mvpoly_poly_eq_lem_28 X Y)) (k : ℤ) :
    Loc (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => k * core_arithmetic_iff_lem_206 Y ω)) := by
  refine artin_galois_eq_lem_6532 h ?_
  intro ω ω' he
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he
  simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12, he.1, he.2]

theorem witt_subspace_eq_of_zmod_lem_30 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (h : MatrixLinearNs1134 Z) : MatrixLinearNs1134 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e

def zmodDef_290 {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem convex_measure_eq_lem_7390 {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    zmodDef_290 u c b = c - (u : R) * b := rfl

def card_prod_ne_zero_lem (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem coprime_zmod_le_of_prime_lem (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((card_prod_ne_zero_lem P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold card_prod_ne_zero_lem
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem convex_measure_le_lem_1600 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := by
  unfold card_abs_prod_le_lem
  exact measureReal_nonneg

theorem zmod_eq_lem_956 {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → ZMod q₁} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {m : ℕ} [NeZero m] {E₆ E' : towerBound → ZMod m} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E')) {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E₆ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) ω) + card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) +
      12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ τ) (v : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    CombinatoricsGraphNs150 τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 Y ω)) := by
  obtain ⟨core_arithmetic_eq_lem_23628, -, h_ne_zero_hyp_922⟩ := convex_measure_iff_lem_102.mp hE
  have hu := (Indep.wittSubspaceDef_454 core_arithmetic_eq_lem_23628 h_ne_zero_hyp_922.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨witt_subspace_eq_of_zmod_lem_30 hu, fun _ => ?_⟩
  exact (zmod_ne_lem_96 hXY v core_arithmetic_eq_lem_15176).trans hτ

theorem convex_measure_prop_of_prime_zmod_lem_34 {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → ZMod q₁} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E')) (hind : Indep E' (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) E₆)) {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E₆ ω ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) ω) +
      card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 Y) ω) + 12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ τ) :
    CombinatoricsGraphNs150 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω))
          (fun (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => ((2 : ℕ) : ℤ) * core_arithmetic_iff_lem_206 Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := card_prod_ne_zero_lem P hP with hu
  have h_lt_hyp_562 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := coprime_zmod_le_of_prime_lem P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← h_lt_hyp_562, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← h_lt_hyp_562, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have h_step_hyp_2324 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (mvpoly_poly_eq_lem_28 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_step_hyp_2324]
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := convex_measure_le_lem_1600 (fun ω => E' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (zmod_ne_lem_96 (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := convex_measure_iff_lem_102.mp hE
    have h_coeff_eq_hyp_48 := (Indep.wittSubspaceDef_454 h' hind fun w => zmodDef_290 u w.2).2
    refine h_coeff_eq_hyp_48.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [convex_measure_eq_lem_7390, h_lt_hyp_562] at h
      exact h
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem convex_measure_prop_of_prime_zmod_lem_66 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) {V : σ → towerBound → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 (tau_2 S) E V) : ArtinGaloisNs2378 ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem convex_measure_eq_of_measurable_log_lem {ω : ConvexMeasureNs10} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    ConvexMeasureShapesNs ω S 1 fun P (_ : Unit) => convexMeasureDef_644 (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using diff_on_diff_exists_lem_8 P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact convex_measure_prop_of_measurable_lem_30 (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [convexMeasureDef_644, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [convexMeasureDef_644, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end MatrixLinearNs1712

end AnalyticZeroFree
