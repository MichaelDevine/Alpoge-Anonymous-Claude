module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodNe
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart6
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370 CombinatoricsGraphNs104

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ConvexMeasureNs912

theorem witt_subspace_eq_of_zmod_lem_30 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (h : MatrixLinearNs1134 Z) : MatrixLinearNs1134 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e

theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

theorem convex_measure_le_lem_1600 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := by
  unfold card_abs_prod_le_lem
  exact measureReal_nonneg

theorem artin_galois_eq_lem_6138 (b : Module.Basis D ℤ O) {q : ℕ} (x : convexMeasureDef_696 D q) (j : D) :
    b.repr (core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  rw [core_arithmetic_iff_lem_206, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem convex_measure_le_lem_2604 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : convexMeasureDef_696 D q) :
    coreArithmeticDef_548 b (((n : ℤ) : O) * core_arithmetic_iff_lem_206 b y) ≤ n * q := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, artin_galois_eq_lem_6138, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end ConvexMeasureNs912

theorem convex_measure_exists_lem_202 (q₁ mvpolyPolyMvpolyDef_40 : ℕ) [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] :
    ∃ (X : towerBound → convexMeasureDef_696 D q₁) (Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) ∧ Loc (mvpoly_poly_eq_lem_28 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := disjoint_exists_lem_62 (convexMeasureDef_696 D q₁ × convexMeasureDef_696 D mvpolyPolyMvpolyDef_40) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem convex_measure_eq_lem_2696 (b : Module.Basis D ℤ O) {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → convexMeasureDef_696 D q₁}
    {Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (k : O) :
    MatrixLinearNs1134 (fun o => coreArithmeticDef_818 b (X o) (k * core_arithmetic_iff_lem_206 b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.mp h
  exact (Indep.wittSubspaceDef_454 hX hXY fun y => Equiv.addRight (zmodDef_370 b q₁ (k * core_arithmetic_iff_lem_206 b y))).1

theorem convex_measure_eq_lem_2228 (b : Module.Basis D ℤ O) {q₁ mvpolyPolyMvpolyDef_40 : ℕ} {X : towerBound → convexMeasureDef_696 D q₁} {Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40}
    (h : Loc (mvpoly_poly_eq_lem_28 X Y)) (k : O) :
    Loc (fun o => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X o) (k * core_arithmetic_iff_lem_206 b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem zmod_ne_lem_44 (b : Module.Basis D ℤ O) {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40]
    {X : towerBound → convexMeasureDef_696 D q₁} {Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (h_witt_hyp_30 : m ≤ mvpolyPolyMvpolyDef_40) :
    ∃ E₆ E' : towerBound → ZMod m, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E') ∧
      Indep E' (mvpoly_poly_eq_lem_28 (fun o => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X o) (6 * core_arithmetic_iff_lem_206 b (Y o)))) E₆) ∧
      card_abs_prod_le_lem (fun ω => E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      card_abs_prod_le_lem (fun ω => E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) ≤ (m : ℝ) / mvpolyPolyMvpolyDef_40 := by
  classical
  obtain ⟨hX, hY, h_step_hyp_10006⟩ := convex_measure_iff_lem_102.mp hXY
  set Z : towerBound → convexMeasureDef_696 D q₁ := fun o => coreArithmeticDef_818 b (X o) (6 * core_arithmetic_iff_lem_206 b (Y o)) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z ∧ Indep Z Y := Indep.wittSubspaceDef_454 hX h_step_hyp_10006 fun y => Equiv.addRight (zmodDef_370 b q₁ (6 * core_arithmetic_iff_lem_206 b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_exists_hyp_268, h_le_hyp_1350, hind, h_sum_hyp_8⟩ :=
    ZmodZmodStruct2 (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (ConvexMeasureNs912.witt_subspace_eq_of_zmod_lem_30 IsConvexMeasureExistsPred82.1) hY.1 (IsConvexMeasureExistsPred82.2.mono (fun ω ω' e => funext fun _ => e) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Y))
      (fun _ => hm₁)
  have h_ne_zero_hyp_1092 : MatrixLinearNs1134 (E ()) := by
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (convex_measure_iff_lem_102.mp h1).1
  have hYW : Indep Y (mvpoly_poly_eq_lem_28 Z (E ())) := by
    refine hind.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨witt_fld, _, _, _, E', Q', matrix_linear_eq_zero_lem_1628, -, h_step_hyp_51786, h_step_hyp_60454, h_inj_hyp_40, h_step_hyp_30420⟩ :=
    ZmodZmodStruct2 (σ := Unit) b ρ hρ (q := fun _ => mvpolyPolyMvpolyDef_40) (X := fun _ => Y)
      (ConvexMeasureNs912.witt_subspace_eq_of_zmod_lem_30 hY) (IsConvexMeasureExistsPred82.1.1.mvpoly_poly_eq_lem_28 h_ne_zero_hyp_1092.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)) (fun _ => h_witt_hyp_30)
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (E' ()) := by
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_60454 (Equiv.funUnique Unit (ZMod m × witt_fld ()))
    exact (convex_measure_iff_lem_102.mp h1).1
  have h_step_hyp_48936 : IsConvexMeasureEqPred184 (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have h_step_hyp_50156 : Indep (E' ()) (mvpoly_poly_eq_lem_28 (fun o => core_arithmetic_iff_lem_206 b (Z o)) (E ())) := by
    refine h_inj_hyp_40.mono h_step_hyp_48936 ?_
    intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have h_ne_zero_hyp_922 : Indep (E ()) (E' ()) :=
    (h_inj_hyp_40.mono h_step_hyp_48936 (CombinatoricsGraphNs104.inj_eq_lem_156 Z (E ()))).symm
  refine ⟨E (), E' (), convex_measure_iff_lem_102.mpr ⟨h_ne_zero_hyp_1092, h_exp_le_hyp_114, h_ne_zero_hyp_922⟩, h_step_hyp_50156, ?_, ?_⟩
  · refine le_trans (ConvexMeasureNs912.convex_measure_le_lem_3416 (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (h_sum_hyp_8 ())
    show E () ω = ρ (core_arithmetic_iff_lem_206 b (Z ω))
    rw [he, h_exists_hyp_268]
  · refine le_trans (ConvexMeasureNs912.convex_measure_le_lem_3416 (B := fun o => Y o ≠ matrix_linear_eq_zero_lem_1628 () (E' () o, Q' () o)) fun ω h he => h ?_) (h_step_hyp_30420 ())
    rw [he, h_step_hyp_51786]

theorem zmod_ne_lem_64 (b : Module.Basis D ℤ O) {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40]
    {X : towerBound → convexMeasureDef_696 D q₁} {Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : towerBound → ZMod m} (v : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    card_abs_prod_le_lem (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
             ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))))) ≤
      card_abs_prod_le_lem (fun ω => E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))))) +
        card_abs_prod_le_lem (fun ω => E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) + 12 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, h_step_hyp_10006⟩ := convex_measure_iff_lem_102.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((n : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))) ≠
      core_arithmetic_iff_lem_206 b (X ω) + ((n : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω)) ≤ 6 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by
    intro n hn
    refine (card_ne_lem_10 b hX (t := fun ω => ((n : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))
      (h_step_hyp_10006.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) fun ω ω' e => by simp only [e]) (B := n * mvpolyPolyMvpolyDef_40)
      fun ω => ConvexMeasureNs912.convex_measure_le_lem_2604 b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * mvpolyPolyMvpolyDef_40 := by positivity
    nlinarith
  have core_arithmetic_eq_lem_23628 : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have mvpolyPolyDef_388 := wrap 6 le_rfl
  simp only [core_arithmetic_eq_lem_23628] at mvpolyPolyDef_388
  have IsMvpolyPolyLtPred22 := wrap v core_arithmetic_eq_lem_15176
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω)))) ∨ E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) →
      ¬(core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))) ≠ core_arithmetic_iff_lem_206 b (X ω) + 6 * core_arithmetic_iff_lem_206 b (Y ω) ∨
        core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))) ≠ core_arithmetic_iff_lem_206 b (X ω) + ((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub core_arithmetic_eq_lem_15176]
    push_cast
    ring
  have h1 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206 key
  have h2 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206
    (A := fun ω => E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω)))) ∨ E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206
    (A := fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))) ≠ core_arithmetic_iff_lem_206 b (X ω) + 6 * core_arithmetic_iff_lem_206 b (Y ω) ∨
        core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))) ≠ core_arithmetic_iff_lem_206 b (X ω) + ((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))
    (B := fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))) ≠ core_arithmetic_iff_lem_206 b (X ω) + 6 * core_arithmetic_iff_lem_206 b (Y ω))
    (C := fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))) ≠ core_arithmetic_iff_lem_206 b (X ω) + ((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have h_eq_hyp_8098 : 12 * (Fintype.card D : ℝ) * mvpolyPolyMvpolyDef_40 / q₁ =
      6 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ + 6 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by ring
  linarith

theorem convex_measure_prop_of_card_zmod_lem_52 (b : Module.Basis D ℤ O) {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40]
    {X : towerBound → convexMeasureDef_696 D q₁} {Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : towerBound → ZMod m} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E')) {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))))) +
      card_abs_prod_le_lem (fun ω => E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) + 12 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ τ) (v : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    IsZmodNePred ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (((v : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω)))) := by
  obtain ⟨core_arithmetic_eq_lem_23628, -, h_ne_zero_hyp_922⟩ := convex_measure_iff_lem_102.mp hE
  have hu := (Indep.wittSubspaceDef_454 core_arithmetic_eq_lem_23628 h_ne_zero_hyp_922 fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨ConvexMeasureNs912.witt_subspace_eq_of_zmod_lem_30 hu, fun _ => (zmod_ne_lem_64 b hXY ρ v core_arithmetic_eq_lem_15176).trans hτ⟩

theorem convex_measure_prop_of_prime_zmod_lem_20 (b : Module.Basis D ℤ O) {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40]
    {X : towerBound → convexMeasureDef_696 D q₁} {Y : towerBound → convexMeasureDef_696 D mvpolyPolyMvpolyDef_40} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E'))
    (hind : Indep E' (mvpoly_poly_eq_lem_28 (fun o => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X o) (6 * core_arithmetic_iff_lem_206 b (Y o)))) E₆)) {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E₆ ω ≠ ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))))) +
      card_abs_prod_le_lem (fun ω => E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) + 12 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ τ) :
    IsZmodNePred ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (6 * core_arithmetic_iff_lem_206 b (Y ω))))
          (fun (_ : Unit) ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) ((((2 : ℕ) : ℤ) : O) * core_arithmetic_iff_lem_206 b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X o) (6 * core_arithmetic_iff_lem_206 b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have h_lt_hyp_562 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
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
    · have h1 := ConvexMeasureNs912.convex_measure_le_lem_1600 (fun ω => E' ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (zmod_ne_lem_64 b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := convex_measure_iff_lem_102.mp hE
    have h_coeff_eq_hyp_48 := (Indep.wittSubspaceDef_454 h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine h_coeff_eq_hyp_48.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, h_lt_hyp_562] at h
      exact h
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem convex_measure_prop_of_zmod_lem_188 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → towerBound → ZMod m} {E' : σ' → towerBound → ZMod m}
    {V : σ → towerBound → O} {V' : σ' → towerBound → O} (h : IsZmodNePred f τ (Sum.elim E E') (Sum.elim V V')) :
    IsZmodNePred f τ E V :=
  ⟨artin_galois_eq_of_inj_lem_6 (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem convex_measure_eq_lem_2486 (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : towerBound → convexMeasureDef_696 D q₀} {Y : towerBound → convexMeasureDef_696 D q'} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (k : O) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g X = (fun o => coreArithmeticDef_818 b (X o) (-k * core_arithmetic_iff_lem_206 b (Y o))) ∧ convex_measure_eq_lem_1760 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.mp h
  obtain ⟨g, hg, h_step_hyp_6388⟩ := combinatorics_graph_eq_lem_4516 hX hXY fun y => Equiv.addRight (zmodDef_370 b q₀ (-k * core_arithmetic_iff_lem_206 b y))
  exact ⟨g, hg, h_step_hyp_6388⟩

end AnalyticZeroFree.Field
