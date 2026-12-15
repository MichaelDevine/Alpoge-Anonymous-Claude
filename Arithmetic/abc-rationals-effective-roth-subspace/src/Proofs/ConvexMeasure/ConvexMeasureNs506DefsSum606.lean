module

public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

section Defs
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (towerBound → ZMod q) → W.M.F)

def sumDef_606 (X : towerBound → ZMod q) (E : towerBound → ZMod P) : W.M.F := ρ • yo (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W X
open Classical in
def IsZmodZmodExistsPred8 (E : towerBound → ZMod P) : W.M.F :=
  if h : ∃ X : towerBound → ZMod q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E) then absDef_484 E (sumDef_606 l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : towerBound → ZMod q} {E : towerBound → ZMod P}
theorem convex_measure_eq_lem_1114 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) : MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) :=
  let ⟨hX, _, hi⟩ := convex_measure_iff_lem_102.1 hu
  (convex_measure_prop_of_zmod_lem_138 hX hi (by tac_step_22)).1
include hy
theorem convex_measure_eq_lem_4912 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) (g : convexMeasureDef_312) : g • sumDef_606 l ρ yo X E = sumDef_606 l ρ yo (convex_measure_eq_lem_1760 g X) (convex_measure_eq_lem_1760 g E) := by
  rw [sumDef_606, convex_measure_eq_lem_3814, smul_comm, hy g _ (convex_measure_eq_lem_1114 hu), smul_comm, convex_measure_eq_lem_5350 g (convex_measure_iff_lem_102.1 hu).1.1]
  rfl
theorem convex_measure_eq_lem_4518 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X E) (sumDef_606 l ρ yo X E) :=
  convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 hy (convex_measure_eq_lem_1114 hu) (by tac_step_22) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 (convex_measure_iff_lem_102.1 hu).1 (convex_measure_eq_lem_7102 _ _) l)
theorem zmod_exists_lem_28 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) : IsZmodZmodExistsPred8 l ρ yo E = absDef_484 E (sumDef_606 l ρ yo X E) := by
  have ex : ∃ X : towerBound → ZMod q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (core_arithmetic_eq_lem_17486 ex.choose_spec hu)
  have mvpolyPolyDef_502 : convex_measure_eq_lem_1760 g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [IsZmodZmodExistsPred8, dite_eq_left ex, ← convex_measure_le_lem_1530 E _ g mvpolyPolyDef_420, convex_measure_eq_lem_4778, convex_measure_eq_lem_4912 l ρ hy ex.choose_spec, mvpolyPolyDef_502, mvpolyPolyDef_420]
theorem zmod_eq_lem_716 : Eqv (IsZmodZmodExistsPred8 l ρ yo : (towerBound → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hE.1
  have hu := matrix_linear_prop_of_lin_indep_zmod_lem_2 hX hE hi
  rw [zmod_exists_lem_28 l ρ hy hu, convex_measure_eq_lem_4778, convex_measure_eq_lem_4912 l ρ hy hu, zmod_exists_lem_28 l ρ hy (X := convex_measure_eq_lem_1760 g X) (E := convex_measure_eq_lem_1760 g E) (hu.convex_measure_eq_lem_1760 g)]
theorem convex_measure_eq_lem_7186 [W.IsDense] {Γ : Type} {Z : towerBound → Γ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) (hi : Indep Z (mvpoly_poly_eq_lem_28 X E)) {a : W.M.F}
    (hN : ConvexMeasureConeNs14 a) (ha : ConvexMeasureConeNs2 Z a) : a ⊞₂ IsZmodZmodExistsPred8 l ρ yo E = absDef_484 (mvpoly_poly_eq_lem_28 Z E) (a ⊞₂ sumDef_606 l ρ yo X E) := by
  rw [convex_measure_eq_lem_5218 hi (inj_eq_lem_156 _ _) hN ha (convex_measure_eq_lem_4518 l ρ hy hu), zmod_exists_lem_28 l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (towerBound → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : ConvexMeasureNs742 T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem convex_measure_le_of_zmod_lem_178 {Δ : Type} {X : towerBound → ZMod q} {A : towerBound → Δ} {V : towerBound → ℤ} {E : towerBound → ZMod (p ^ n)} (hX : MatrixLinearNs1134 X)
    (hi : Indep X A) (hV : IsConvexMeasureEqPred184 V A) (hE : IsConvexMeasureEqPred184 E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvpolyPolyDef_12 X fun ω => V ω - core_arithmetic_iff_lem_206 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (convex_measure_eq_lem_5114 hi fun ω ω' e => by simp only [core_arithmetic_iff_lem_206, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zmod_le_lem_2, sub_self]
  · have h₁ := zmod_le_lem_82 E ω
    have h₂ : (core_arithmetic_iff_lem_206 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast abs_zmod_le_lem_10 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem zmod_eq_lem_84 : IsConvexMeasureLePred118 (ρ * δ) (IsZmodZmodExistsPred8 l ρ yo : (towerBound → ZMod (p ^ n)) → W.M.F) fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E := fun E E₀ hu => by
  obtain ⟨submoduleDef_44, h_step_hyp_30172, h_step_hyp_43428⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨X, h_step_hyp_17554, iX⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hu.1
  obtain ⟨h_step_hyp_35458, h_step_hyp_32772⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E₀) h_step_hyp_17554 iX (by tac_step_22)
  obtain ⟨h_step_hyp_9118, h_step_hyp_53114⟩ := shift submoduleDef_44 h_step_hyp_43428 (core_arithmetic_eq_lem_17244 E₀)
  obtain ⟨h_eq_hyp_4052, IsPolynomialRingsLtPred158⟩ := convex_measure_prop_of_zmod_lem_138 (V := fun ω => -core_arithmetic_iff_lem_206 E ω) h_step_hyp_17554 iX (by tac_step_22)
  set E' := fun ω => E ω + E₀ ω with h_exp_le_hyp_114
  have i₀ : Indep E₀ (mvpoly_poly_eq_lem_28 X E) := convex_measure_prop_lem_478 iX h_step_hyp_43428
  have h_step_hyp_46120 : Indep (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E₀)) (mvpoly_poly_eq_lem_28 E' E₀) := convex_measure_eq_lem_5114 h_step_hyp_32772 (by rw [h_exp_le_hyp_114]; tac_step_22)
  have i₁ : Indep E₀ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E₀)) E') := convex_measure_prop_lem_478 h_step_hyp_46120 h_step_hyp_53114
  have p₀ := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 submoduleDef_44 (convex_measure_eq_lem_5114 iX (convex_measure_eq_lem_7102 _ _))
  have p₁ := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_35458 h_step_hyp_9118 (convex_measure_eq_lem_5114 h_step_hyp_46120 (convex_measure_eq_lem_7102 _ _))
  have h_step_hyp_52440 := (convex_measure_eq_lem_3042 (W := W) h_step_hyp_30172.1).smul l
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 E₀ (l • IsMvpolyPolyIdealEqZeroPred12 W E₀) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_30172.1) l
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₀ E') (mvpoly_poly_eq_lem_28 E₀ E) ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₀ E) (mvpoly_poly_eq_lem_28 E₀ E') := by
    refine ⟨by rw [h_exp_le_hyp_114]; tac_step_22, fun ω ω' e => ?_⟩
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, h_exp_le_hyp_114] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [convex_measure_eq_lem_5090 _ (l • IsMvpolyPolyIdealEqZeroPred12 W E₀), convex_measure_eq_lem_5090 _ (l • IsMvpolyPolyIdealEqZeroPred12 W E₀), convex_measure_eq_lem_7186 l ρ hy p₁ i₁ h_step_hyp_52440 IsArtinGaloisExistsPred252, convex_measure_eq_lem_7186 l ρ hy p₀ i₀ h_step_hyp_52440 IsArtinGaloisExistsPred252,
    convex_measure_eq_lem_4194 part.1 part.2]
  refine (convex_measure_le_lem_992 _ _ _).trans ?_
  have merge : ∀ {Y : towerBound → ZMod q} {L : towerBound → ZMod (p ^ n)}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y L) → Indep E₀ (mvpoly_poly_eq_lem_28 Y L) →
      l • IsMvpolyPolyIdealEqZeroPred12 W E₀ ⊞₂ sumDef_606 l ρ yo Y L = ρ • yo (mvpolyPolyDef_12 Y fun ω => -core_arithmetic_iff_lem_206 L ω) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E₀ Y) := fun {Y L} hY hi => by
    rw [sumDef_606, convex_measure_eq_lem_6716 hi h_step_hyp_52440 IsArtinGaloisExistsPred252 (convex_measure_prop_lem_1136 hy (convex_measure_eq_lem_1114 hY) (by tac_step_22) ρ)
      (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 (convex_measure_iff_lem_102.1 hY).1 (convex_measure_eq_lem_7102 _ _) l), (convex_measure_eq_zero_lem_1022 (convex_measure_eq_lem_5114 hi (convex_measure_eq_lem_7102 _ _))).1,
      convex_measure_eq_lem_5054]
  have statement_type_bridge : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E₀ (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E₀))) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E₀ X) := by
    refine convex_measure_eq_lem_5488 (by tac_step_22) fun ω ω' e => ?_
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, mvpolyPolyDef_12, core_arithmetic_iff_lem_206] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_type_bridge]
  refine (core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := convex_measure_le_of_zmod_lem_178 hj hP hm (V := fun ω => core_arithmetic_iff_lem_206 E ω + core_arithmetic_iff_lem_206 E₀ ω) (E := E') h_eq_hyp_4052 IsPolynomialRingsLtPred158 (by tac_step_22) (by rw [h_exp_le_hyp_114]; tac_step_22)
    (fun ω => by simp [zmod_le_lem_2, h_exp_le_hyp_114]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (core_arithmetic_iff_lem_206 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast abs_zmod_le_lem_10 E ω
      have h₂ : (core_arithmetic_iff_lem_206 E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast abs_zmod_le_lem_10 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [zmod_le_lem_82 E ω, zmod_le_lem_82 E₀ ω]
  convert carry using 3
  funext ω
  simp only [mvpolyPolyDef_12]
  push_cast
  ring

theorem convex_measure_le_of_zmod_lem_130 {E E' : towerBound → ZMod (p ^ n)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    dist (ρ • convexMeasureDef_912 η lam • T.G j E' ⊞₂ IsZmodZmodExistsPred8 l ρ yo (mvpolyPolyDef_42 E E' p)) (ρ • convexMeasureDef_912 η lam • T.G j E' ⊞₂ IsZmodZmodExistsPred8 l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨submoduleDef_44, h_step_hyp_9118, h_step_hyp_43428⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨X, h_step_hyp_17554, iX⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hu.1
  have fL : IsConvexMeasureEqPred184 (mvpolyPolyDef_42 E E' p) (mvpoly_poly_eq_lem_28 E E') := by unfold mvpolyPolyDef_42; tac_step_22
  obtain ⟨h_step_hyp_62058, iL⟩ : MatrixLinearNs1134 (mvpolyPolyDef_42 E E' p) ∧ Indep (mvpolyPolyDef_42 E E' p) E' := shift submoduleDef_44 h_step_hyp_43428 (by tac_step_22)
  have i₀ : Indep E' (mvpoly_poly_eq_lem_28 X E) := convex_measure_prop_lem_478 iX h_step_hyp_43428
  have i₁ : Indep E' (mvpoly_poly_eq_lem_28 X (mvpolyPolyDef_42 E E' p)) := convex_measure_prop_lem_478 (convex_measure_eq_lem_5114 iX (core_arithmetic_eq_lem_21136 fL (inj_eq_lem_156 _ _))) iL
  have p₀ := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 submoduleDef_44 (convex_measure_eq_lem_5114 iX (convex_measure_eq_lem_7102 _ _))
  have p₁ := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 h_step_hyp_62058 (convex_measure_eq_lem_5114 iX fL)
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have h_le_hyp_672 := ((convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_9118).smul (convexMeasureDef_912 η lam)).smul ρ
  have mvpolyPolyAbsDef_50 : ConvexMeasureConeNs2 E' (ρ • convexMeasureDef_912 η lam • T.G j E') := convex_measure_eq_lem_7566 (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_step_hyp_9118 (core_arithmetic_eq_lem_17244 _) _) ρ
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E' E) (mvpoly_poly_eq_lem_28 E' (mvpolyPolyDef_42 E E' p)) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, mvpolyPolyDef_42] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [convex_measure_eq_lem_7186 l ρ hy p₁ i₁ h_le_hyp_672 mvpolyPolyAbsDef_50, convex_measure_eq_lem_7186 l ρ hy p₀ i₀ h_le_hyp_672 mvpolyPolyAbsDef_50,
    convex_measure_eq_lem_4194 (Z := mvpoly_poly_eq_lem_28 E' (mvpolyPolyDef_42 E E' p)) (Z' := mvpoly_poly_eq_lem_28 E' E) (by unfold mvpolyPolyDef_42; tac_step_22) part]
  refine (convex_measure_le_lem_992 _ _ _).trans ?_
  have merge : ∀ {L : towerBound → ZMod (p ^ n)}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X L) → Indep E' (mvpoly_poly_eq_lem_28 X L) →
      ρ • convexMeasureDef_912 η lam • T.G j E' ⊞₂ sumDef_606 l ρ yo X L =
        ρ • (yo (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 L ω) ⊞₂ convexMeasureDef_912 η lam • T.G j E') ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W X := fun {L} hL hi => by
    rw [sumDef_606, (convex_measure_eq_lem_3186 hi h_le_hyp_672 mvpolyPolyAbsDef_50 (convex_measure_prop_lem_1136 hy (convex_measure_eq_lem_1114 hL) (by tac_step_22) ρ)
      (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_17554 (convex_measure_eq_lem_7102 _ _) l)).2, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 (ρ • convexMeasureDef_912 η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨h_eq_hyp_4052, IsPolynomialRingsLtPred158⟩ := convex_measure_prop_of_zmod_lem_138 (V := fun ω => -core_arithmetic_iff_lem_206 E ω) h_step_hyp_17554 iX (by tac_step_22)
  obtain ⟨tensorLiouvilleDef_56, i₂⟩ := convex_measure_prop_of_zmod_lem_138 (V := fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) h_eq_hyp_4052 IsPolynomialRingsLtPred158 (by tac_step_22)
  have two := hP.two _ E' (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_4052 h_step_hyp_9118 (convex_measure_eq_lem_5114 IsPolynomialRingsLtPred158 (inj_eq_lem_156 _ _)))
  have carry := convex_measure_le_of_zmod_lem_178 hj hP hm (V := fun ω => core_arithmetic_iff_lem_206 E ω + p * core_arithmetic_iff_lem_206 E' ω) (E := mvpolyPolyDef_42 E E' p) tensorLiouvilleDef_56 i₂ (by tac_step_22) fL
    (fun ω => by simp [zmod_le_lem_2, mvpolyPolyDef_42]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (core_arithmetic_iff_lem_206 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast abs_zmod_le_lem_10 E ω
      have h₂ : (p : ℝ) * (core_arithmetic_iff_lem_206 E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast abs_zmod_le_lem_10 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (core_arithmetic_iff_lem_206 E' ω : ℝ) := mul_nonneg (by positivity) (zmod_le_lem_82 E' ω)
      push_cast
      constructor <;> linarith [zmod_le_lem_82 E ω]
  rw [show (mvpolyPolyDef_12 (mvpolyPolyDef_12 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) fun ω => core_arithmetic_iff_lem_206 E ω + p * core_arithmetic_iff_lem_206 E' ω - core_arithmetic_iff_lem_206 (mvpolyPolyDef_42 E E' p) ω) =
    mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 (mvpolyPolyDef_42 E E' p) ω from funext fun ω => by simp only [mvpolyPolyDef_12]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((core_arithmetic_ne_zero_lem_660 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
