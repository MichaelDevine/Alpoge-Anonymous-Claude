module

public import Proofs.ConvexMeasure.ConvexMeasureNs2122CoreArithmeticNe
public import Proofs.ConvexMeasure.HeightsSumMemDisjointPart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
public import Proofs.MatrixLinear.MatrixLinearNs370CoreArithmeticEq
import Proofs.CoreArithmetic.HeightsMatrixLinearEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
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
theorem convex_measure_lt_lem_390 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (v : Fin 3) :
    IsMatrixLinearLePred W l q l₁ l₂ v = convexMeasureDef_462 W l (convexMeasureDef_760 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem convex_measure_prop_lem_56 : DependsOn (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) (convexMeasureDef_668 q l₁ l₂ : Set CombinatoricsGraphNs16) :=
  fun _ _ h => by
    simp [convexMeasureDef_668] at h
    simp [MatrixLinearNs370.mvpoly_poly_eq_lem_28, IsMvpolyPolyLtPred22, h]
theorem convex_measure_eq_lem_594 (v : Fin 3) : DependsOn (convexMeasureDef_760 q l₁ l₂ v) (convexMeasureDef_668 q l₁ l₂ : Set CombinatoricsGraphNs16) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (convex_measure_prop_lem_56 h)
    fin_cases v <;> simp [convexMeasureDef_760, h₁, h₂]
theorem convex_measure_eq_of_prime_lem_48 {A : MatrixLinearNs110} (P : Nat.Primes) (v : Fin 3) :
    A.primeDef_126 P (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v) = IsMatrixLinearLePred (A.res P) l q l₁ l₂ v := by
  simp only [convex_measure_lt_lem_390]
  exact prime_eq_lem_218 P ⟨_, convex_measure_eq_lem_594 v⟩
theorem convex_measure_eq_of_prime_lem_56 {A : MatrixLinearNs110} (P : Nat.Primes) :
    A.primeDef_126 P (convexMeasureDef_374 A.toConvexMeasureNs210 l q l₁ l₂) = convexMeasureDef_374 (A.res P) l q l₁ l₂ :=
  prime_eq_lem_218 P ⟨_, convex_measure_prop_lem_56⟩
private theorem convex_measure_lt_lem_408 (hq : 2 ≤ q) (a : ℕ) : IsMvpolyPolyLtPred22 q a = fun ω => (MatrixLinearNs370.artinGaloisDef_50 q a ω).val := by
  funext ω
  simp only [IsMvpolyPolyLtPred22, MatrixLinearNs370.artinGaloisDef_50, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem inj_eq_lem_580 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 q l₁) (MatrixLinearNs370.artinGaloisDef_50 q l₂)) :=
  CoreArithmeticNs1348.core_arithmetic_eq_of_surj_lem_8 (MatrixLinearNs370.convex_measure_eq_lem_5760 hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem matrix_linear_ne_lem_4 [NeZero q] {U V : towerBound → ZMod q} (h : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 U V))
    (v : Fin 3) :
    MatrixLinearNs1134 (![U, U + V, V] v) ∧ MatrixLinearNs370.IsConvexMeasureEqPred184 (![U, U + V, V] v) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := MatrixLinearNs370.convex_measure_iff_lem_102.1 h
    fin_cases v
    exacts [hU, CoreArithmeticNs1348.convex_measure_eq_lem_792 h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : ConvexMeasureNs210 K)
private theorem convex_measure_eq_of_inj_lem_12 {Γ Δ : Type} (Z : towerBound → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    convexMeasureDef_462 W l (fun ω => f (Z ω)) = convexMeasureDef_462 W l Z :=
  congrArg (fun s => l • W.F (ConvexMeasureNs406.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem convex_measure_exists_lem_378 {U V : towerBound → ZMod q} (v : Fin 3) :
    ![convexMeasureDef_462 W l U, convexMeasureDef_462 W l (U + V), convexMeasureDef_462 W l V] v = convexMeasureDef_462 W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem convex_measure_eq_lem_5532 [NeZero q] (hq : 2 ≤ q) : IsMatrixLinearLePred W l q l₁ l₂ =
    ![convexMeasureDef_462 W l (MatrixLinearNs370.artinGaloisDef_50 q l₁), convexMeasureDef_462 W l (MatrixLinearNs370.artinGaloisDef_50 q l₁ + MatrixLinearNs370.artinGaloisDef_50 q l₂),
      convexMeasureDef_462 W l (MatrixLinearNs370.artinGaloisDef_50 q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (convexMeasureDef_462 W l) ?_).trans (convex_measure_eq_of_inj_lem_12 W _ (ZMod.val_injective q))
    funext ω
    simp [convex_measure_lt_lem_408 hq, ZMod.val_add]
private theorem convex_measure_eq_lem_2592 [NeZero q] (hq : 2 ≤ q) :
    convexMeasureDef_374 W l q l₁ l₂ =
      convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 q l₁) (MatrixLinearNs370.artinGaloisDef_50 q l₂)) := by
  refine Eq.trans ?_ (convex_measure_eq_of_inj_lem_12 W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [convexMeasureDef_374, convex_measure_lt_lem_408 hq, convex_measure_lt_lem_408 hq]
  rfl
end WittSubspaceNs1054

theorem log_eq_lem_192 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_374 W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsMatrixLinearLePred W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (IsMatrixLinearLePred W l q l₁ l₂ v) (convexMeasureDef_374 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := inj_eq_lem_580 hq h
  rw [convex_measure_eq_lem_2592 W hq, convex_measure_eq_lem_5532 W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [convex_measure_eq_lem_7586 W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := matrix_linear_ne_lem_4 h2 v
  rw [convex_measure_exists_lem_378, convex_measure_eq_lem_7586 W _ u.1, CoreArithmeticNs3666.convex_measure_eq_lem_500, convex_measure_eq_lem_7326 W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem log_le_lem_80 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (matrixMatrixDef_14 ρ (IsMatrixLinearLePred W l q l₁ l₂ v)) (IsMatrixLinearLePred W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (matrix_linear_ne_lem_4 (inj_eq_lem_580 hq h) v).1
  rw [convex_measure_eq_lem_5532 W hq, convex_measure_exists_lem_378, dist_comm]
  simpa [u.H] using convex_measure_le_lem_2548 W l u.1 hρ
theorem log_le_lem_1532 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : ConvexMeasureNs210 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 2 (MatrixLinearNs1366 K) (IsMatrixLinearLePred W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [convex_measure_eq_lem_5532 W (by omega), CoreArithmeticNs1348.core_arithmetic_eq_lem_21870 2 W.mass]
  exact CoreArithmeticNs1348.log_le_of_zmod_lem_14 W l (by omega) ho (inj_eq_lem_580 (by omega) h)
theorem log_le_lem_1538 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C} (hA : d.IsLogLePred30 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) (fun v => matrixMatrixDef_14 ρ (IsMatrixLinearLePred A.toConvexMeasureNs210 l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (core_arithmetic_le_of_prime_lem_70 hA (fun v => by simp only [convex_measure_lt_lem_390]; exact prime_abs_le_lem_4 hA ⟨_, convex_measure_eq_lem_594 v⟩)
    (fun v => convex_measure_iff_lem_66 ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (primeDef_4 2 (MatrixLinearNs1366 _) (IsMatrixLinearLePred (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (log_le_lem_1532 _ l hq ho h _)))
    ((sum_le_of_inj_lem_14 (A.res ⟨2, Nat.prime_two⟩).mass 2 inj_lt_lem_28 _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((core_arithmetic_ne_zero_of_prime_lem_2 _ _).trans
        (congrArg (matrixMatrixDef_14 ρ) (convex_measure_eq_of_prime_lem_48 _ v)))).trans_le (log_le_lem_80 _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
