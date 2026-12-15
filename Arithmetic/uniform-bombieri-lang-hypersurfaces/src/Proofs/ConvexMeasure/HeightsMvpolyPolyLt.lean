module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
public import Proofs.ConvexMeasure.HeightsSumMemDisjoint
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
public import Proofs.CoreArithmetic.HeightsCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1348MatrixLinearEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

def IsMvpolyPolyLtPred22 (q l : ℕ) : towerBound → ℕ := fun ω => ω (MatrixLinearNs370.val_iff_lem_8 q l)
def IsMatrixLinearLePred {K : Type} [Field K] (W : ConvexMeasureNs210 K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![convexMeasureDef_462 W l (IsMvpolyPolyLtPred22 q l₁), convexMeasureDef_462 W l fun ω => (IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) % q, convexMeasureDef_462 W l (IsMvpolyPolyLtPred22 q l₂)]
def convexMeasureDef_374 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))

def convexMeasureDef_760 (q l₁ l₂ : ℕ) : Fin 3 → towerBound → ℕ := ![IsMvpolyPolyLtPred22 q l₁, fun ω => (IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) % q, IsMvpolyPolyLtPred22 q l₂]
def convexMeasureDef_668 (q l₁ l₂ : ℕ) : Finset CombinatoricsGraphNs16 := {MatrixLinearNs370.val_iff_lem_8 q l₁, MatrixLinearNs370.val_iff_lem_8 q l₂}
section WittSubspaceNs1054
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem convex_measure_lt_lem_390 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (v : Fin 3) : IsMatrixLinearLePred W l q l₁ l₂ v = convexMeasureDef_462 W l (convexMeasureDef_760 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem convex_measure_prop_lem_56 : DependsOn (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) (convexMeasureDef_668 q l₁ l₂ : Set CombinatoricsGraphNs16) := fun ω ω' h => by
  simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28, IsMvpolyPolyLtPred22, h (MatrixLinearNs370.val_iff_lem_8 q l₁) (by simp [convexMeasureDef_668]), h (MatrixLinearNs370.val_iff_lem_8 q l₂) (by simp [convexMeasureDef_668])]
theorem convex_measure_eq_lem_594 (v : Fin 3) : DependsOn (convexMeasureDef_760 q l₁ l₂ v) (convexMeasureDef_668 q l₁ l₂ : Set CombinatoricsGraphNs16) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (convex_measure_prop_lem_56 h)
  fin_cases v <;> simp [convexMeasureDef_760, h₁, h₂]

theorem convex_measure_eq_of_prime_lem_48 {A : MatrixLinearNs110} (P : Nat.Primes) (v : Fin 3) :
    A.primeDef_126 P (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v) = IsMatrixLinearLePred (A.res P) l q l₁ l₂ v := by
  rw [convex_measure_lt_lem_390, convex_measure_lt_lem_390, prime_eq_lem_218 P ⟨_, convex_measure_eq_lem_594 v⟩]
theorem convex_measure_eq_of_prime_lem_56 {A : MatrixLinearNs110} (P : Nat.Primes) :
    A.primeDef_126 P (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) = convexMeasureDef_374 (A.res P) l q l₁ l₂ :=
  prime_eq_lem_218 P ⟨_, convex_measure_prop_lem_56⟩

private theorem convex_measure_lt_lem_408 (hq : 2 ≤ q) (a : ℕ) : IsMvpolyPolyLtPred22 q a = fun ω => (MatrixLinearNs370.artinGaloisDef_50 q a ω).val := funext fun ω => by
  have lt : (ω (MatrixLinearNs370.val_iff_lem_8 q a) : ℕ) < q - 2 + 2 := (ω (MatrixLinearNs370.val_iff_lem_8 q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem inj_eq_lem_580 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 q l₁) (MatrixLinearNs370.artinGaloisDef_50 q l₂)) :=
  CoreArithmeticNs1348.core_arithmetic_eq_of_surj_lem_8 (MatrixLinearNs370.convex_measure_eq_lem_5760 hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K)
private theorem convex_measure_eq_of_inj_lem_12 {Γ Δ : Type} (Z : towerBound → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    convexMeasureDef_462 W l (fun ω => f (Z ω)) = convexMeasureDef_462 W l Z :=
  congrArg (l • ·) (MatrixLinearNs370.convex_measure_eq_lem_5488 (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem convex_measure_eq_lem_5532 [NeZero q] (hq : 2 ≤ q) : IsMatrixLinearLePred W l q l₁ l₂ =
    ![convexMeasureDef_462 W l (MatrixLinearNs370.artinGaloisDef_50 q l₁), convexMeasureDef_462 W l (MatrixLinearNs370.artinGaloisDef_50 q l₁ + MatrixLinearNs370.artinGaloisDef_50 q l₂), convexMeasureDef_462 W l (MatrixLinearNs370.artinGaloisDef_50 q l₂)] := by
  simp only [IsMatrixLinearLePred, convex_measure_lt_lem_408 hq, ← ZMod.val_add, convex_measure_eq_of_inj_lem_12 W _ (ZMod.val_injective q)]
  rfl
private theorem convex_measure_eq_lem_2592 [NeZero q] (hq : 2 ≤ q) :
    convexMeasureDef_374 W l q l₁ l₂ = convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 q l₁) (MatrixLinearNs370.artinGaloisDef_50 q l₂)) := by
  rw [convexMeasureDef_374, convex_measure_lt_lem_408 hq, convex_measure_lt_lem_408 hq]
  exact convex_measure_eq_of_inj_lem_12 W (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 q l₁) (MatrixLinearNs370.artinGaloisDef_50 q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end WittSubspaceNs1054

theorem log_eq_lem_192 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_374 W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsMatrixLinearLePred W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (IsMatrixLinearLePred W l q l₁ l₂ v) (convexMeasureDef_374 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have deriv_norm_eventually_lem := inj_eq_lem_580 hq h
  have nested : ∀ {Z : towerBound → ZMod q}, MatrixLinearNs1134 Z → MatrixLinearNs370.IsConvexMeasureEqPred184 Z (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 q l₁) (MatrixLinearNs370.artinGaloisDef_50 q l₂)) →
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_462 W l Z) (convexMeasureDef_374 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun IsConvexMeasureExistsPred82 fn => by
    rw [convex_measure_eq_lem_2592 W hq, CoreArithmeticNs3666.convex_measure_eq_lem_500, convex_measure_eq_lem_7326 W _ _ deriv_norm_eventually_lem.1 fn, IsConvexMeasureExistsPred82.H, ZMod.card]
    exact ⟨CoreArithmeticNs1348.log_card_zmod_eq_lem W l IsConvexMeasureExistsPred82, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [convex_measure_eq_lem_2592 W hq, convex_measure_eq_lem_7586 W _ deriv_norm_eventually_lem.1, deriv_norm_eventually_lem.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [convex_measure_eq_lem_5532 W hq]
    fin_cases v
    · exact nested (MatrixLinearNs370.convex_measure_iff_lem_102.1 deriv_norm_eventually_lem).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (CoreArithmeticNs1348.convex_measure_eq_lem_792 deriv_norm_eventually_lem) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (MatrixLinearNs370.convex_measure_iff_lem_102.1 deriv_norm_eventually_lem).2.1 fun _ _ e => congrArg Prod.snd e
theorem log_le_lem_80 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (matrixMatrixDef_14 ρ (IsMatrixLinearLePred W l q l₁ l₂ v)) (IsMatrixLinearLePred W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (convexMeasureDef_760 q l₁ l₂ v) := ⟨_, convex_measure_eq_lem_594 v⟩
  rw [← ((log_eq_lem_192 W l hq h).2 v).1, convex_measure_lt_lem_390, convex_measure_eq_lem_7586 _ _ loc, dist_comm]
  exact convex_measure_le_lem_2548 _ l loc hρ
theorem log_le_lem_1532 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : ConvexMeasureNs210 K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 2 (MatrixLinearNs1366 K) (IsMatrixLinearLePred W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [convex_measure_eq_lem_5532 W (by omega), CoreArithmeticNs1348.core_arithmetic_eq_lem_21870 2 W.mass]
  exact CoreArithmeticNs1348.log_le_of_zmod_lem_14 W l (by omega) ho (inj_eq_lem_580 (by omega) h)
theorem log_le_lem_1538 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C} (hA : d.IsLogLePred30 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) (fun v => matrixMatrixDef_14 ρ (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := core_arithmetic_le_of_prime_lem_70 hA (y := fun v => matrixMatrixDef_14 ρ (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v))
    (fun v => convex_measure_lt_lem_390 A.toConvexMeasureNs210 v ▸ prime_abs_le_lem_4 hA ⟨_, convex_measure_eq_lem_594 v⟩) (fun v => convex_measure_iff_lem_66 ρ _) P
  simp only [core_arithmetic_ne_zero_of_prime_lem_2, convex_measure_eq_of_prime_lem_48] at red
  have sum_ne_zero_of_abs_lem := (sum_le_of_inj_lem_14 (A.res P).mass P inj_lt_lem_28 (fun v => matrixMatrixDef_14 ρ (IsMatrixLinearLePred (A.res P) l q l₁ l₂ v))
    (IsMatrixLinearLePred (A.res P) l q l₁ l₂) (0 : PrimeZmodPrimeStruct P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => log_le_lem_80 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum_ne_zero_of_abs_lem
  have h_zmod_eq_hyp_36 := Real.le_sqrt_of_sq_le (log_le_lem_1532 (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : PrimeZmodPrimeStruct P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add sum_ne_zero_of_abs_lem h_zmod_eq_hyp_36).trans_eq (add_comm _ _)))

end PlacedTensorLiouville.Heights
