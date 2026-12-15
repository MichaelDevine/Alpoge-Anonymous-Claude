module

public import Proofs.ArtinGalois.ArtinGaloisNs1802ArtinGaloisIff
public import Proofs.CoreArithmetic.TensorRestrictsCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs254
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field

theorem abs_lt_lem_154 {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine abs_lt_lem_154 hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem artin_galois_eq_lem_10592 {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def IsZmodZmodLtPred10 (P r : ℕ) (x : convexMeasureDef_696 D (P ^ r)) : Fin r → convexMeasureDef_696 D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem bij_lt_lem_6 (P r : ℕ) [NeZero P] : Function.Bijective (IsZmodZmodLtPred10 (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine abs_lt_lem_154 hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [IsZmodZmodLtPred10] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem artin_galois_iff_lem_416 {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← artin_galois_eq_lem_10592 (P := P) a hi, ← artin_galois_eq_lem_10592 (P := P) b hi, h]
  · intro h
    refine abs_lt_lem_154 hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [artin_galois_eq_lem_10592 a hi, artin_galois_eq_lem_10592 b hi]
    exact h i hi

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs254

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs254
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

def matrix_linear_le_lem_12 (F : E.ArtinGaloisNs662) (i : Fin F.S.r) : towerBound → convexMeasureDef_696 E.w.D F.S.P :=
  fun ω => IsZmodZmodLtPred10 F.S.P F.S.r (F.X.tensor_liouville_le_lem_2 F.S.r ω) i

theorem artin_galois_iff_lem_296 (F : E.ArtinGaloisNs662) (k : ℕ) (ω ω' : towerBound) :
    F.X.tensor_liouville_le_lem_2 k ω = F.X.tensor_liouville_le_lem_2 k ω' ↔ ∀ c, (F.X.IsAbsLePred26 ω c).val % F.S.P ^ k = (F.X.IsAbsLePred26 ω' c).val % F.S.P ^ k := by
  simp only [Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.tensor_liouville_le_lem_2, Local2.CoreArithmeticNs3248.zmodDef_106, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem artin_galois_iff_lem_320 (F : E.ArtinGaloisNs662) (i : Fin F.S.r) (ω ω' : towerBound) :
    matrix_linear_le_lem_12 F i ω = matrix_linear_le_lem_12 F i ω' ↔ ∀ c, (F.X.IsAbsLePred26 ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.IsAbsLePred26 ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [matrix_linear_le_lem_12, IsZmodZmodLtPred10, Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.tensor_liouville_le_lem_2, Local2.CoreArithmeticNs3248.zmodDef_106, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', artin_galois_eq_lem_10592 _ i.isLt, artin_galois_eq_lem_10592 _ i.isLt]

theorem artin_galois_lt_lem_542 (F : E.ArtinGaloisNs662) :
    ∃ 𝒦 : Set E.w.W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.tensor_liouville_le_lem_2 (j + 1)) ∈ 𝒦) ∧
      IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ∈ 𝒦 ∧ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (bij_lt_lem_6 (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1)))))
  have h_step_hyp_27402 : MatrixLinearNs1134 (fun ω => ((fun i => matrix_linear_le_lem_12 F i ω), F.X.V ω, F.X.A ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (Local2.CoreArithmeticNs3248.TensorRestricts.core_arithmetic_eq_lem_14296 F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => convexMeasureDef_696 E.w.D F.S.cardSumZmodDef
    | some none => ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1)))
    | some (some _) => convexMeasureDef_696 E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (convexMeasureDef_696 E.w.D F.S.cardSumZmodDef))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (convexMeasureDef_696 E.w.D F.S.P))
  let X : ∀ o, towerBound → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => matrix_linear_le_lem_12 F i
  let e2 : ((Fin F.S.r → convexMeasureDef_696 E.w.D F.S.P) × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : MatrixLinearNs1134 (fun ω o => X o ω) := by
    have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_27402 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := ArtinGaloisNs1802.artin_galois_mem_lem_922 (E := E) hX
  have hV : IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, IsMvpolyPolyIdealEqZeroPred12 E.w.W (matrix_linear_le_lem_12 F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : MatrixLinearNs1134 (fun ω a => matrix_linear_le_lem_12 F a ω) :=
    ((convex_measure_iff_lem_102 (E := fun ω a => matrix_linear_le_lem_12 F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 h_step_hyp_27402).1
  have key : ∀ j, j ≤ F.S.r → IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.tensor_liouville_le_lem_2 j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.tensor_liouville_le_lem_2 0) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun _ : towerBound => ()) :=
        convex_measure_eq_lem_5488 (fun ω ω' _ => (artin_galois_iff_lem_296 F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, convex_measure_eq_zero_lem_312]
      exact h.zero
    | succ j ih =>
      intro hj
      have h_le_hyp_10940 : j < F.S.r := hj
      let combinatoricsGraphDef_306 : Fin F.S.r := ⟨j, h_le_hyp_10940⟩
      have hI : PlacedTensorLiouville.MatrixLinearNs370.Indep (F.X.tensor_liouville_le_lem_2 j) (matrix_linear_le_lem_12 F combinatoricsGraphDef_306) := by
        refine core_arithmetic_eq_of_zmod_lem_44 hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω combinatoricsGraphDef_306 (lt_irrefl j))
        refine (artin_galois_iff_lem_296 F j ω ω').2 fun c => (artin_galois_iff_lem_416 hP j _ _).2 fun i hi => ?_
        exact (artin_galois_iff_lem_320 F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have coreArithmeticDef_660 : IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.tensor_liouville_le_lem_2 (j + 1)) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (mvpoly_poly_eq_lem_28 (F.X.tensor_liouville_le_lem_2 j) (matrix_linear_le_lem_12 F combinatoricsGraphDef_306)) := by
        refine convex_measure_eq_lem_5488 (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have h_step_hyp_25444 : (F.X.tensor_liouville_le_lem_2 j ω, matrix_linear_le_lem_12 F combinatoricsGraphDef_306 ω) = (F.X.tensor_liouville_le_lem_2 j ω', matrix_linear_le_lem_12 F combinatoricsGraphDef_306 ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h_step_hyp_25444
          refine (artin_galois_iff_lem_296 F (j + 1) ω ω').2 fun c => (artin_galois_iff_lem_416 hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (artin_galois_iff_lem_416 hP j _ _).1 ((artin_galois_iff_lem_296 F j ω ω').1 h1 c) i hi
          · exact (artin_galois_iff_lem_320 F combinatoricsGraphDef_306 ω ω').1 h2 c
        · have hm := (artin_galois_iff_lem_296 F (j + 1) ω ω').1 hω
          show (F.X.tensor_liouville_le_lem_2 j ω, matrix_linear_le_lem_12 F combinatoricsGraphDef_306 ω) = (F.X.tensor_liouville_le_lem_2 j ω', matrix_linear_le_lem_12 F combinatoricsGraphDef_306 ω')
          refine Prod.ext ((artin_galois_iff_lem_296 F j ω ω').2 fun c => ?_) ((artin_galois_iff_lem_320 F combinatoricsGraphDef_306 ω ω').2 fun c => ?_)
          · exact (artin_galois_iff_lem_416 hP j _ _).2 fun i hi => (artin_galois_iff_lem_416 hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (artin_galois_iff_lem_416 hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [coreArithmeticDef_660, (convex_measure_eq_zero_lem_1022 hI).1]
      exact h.box _ (ih (by omega)) _ (hD combinatoricsGraphDef_306)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs254

end
