module

public import Proofs.ArtinGalois.ArtinGaloisNs254AbsLt154
public import Proofs.CoreArithmetic.ConvexMeasureNs90CoreArithmeticEq
public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs3014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

theorem card_eq_lem_624 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hZ' : MatrixLinearNs1134 Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨h_step_hyp_41136, -⟩ := IsConvexMeasureExistsPred82.surjective (Classical.arbitrary Γ)
  have e1 := IsConvexMeasureExistsPred82.2 (Z h_step_hyp_41136)
  have e2 := hZ'.2 (Z' h_step_hyp_41136)
  have ev : (fun ω => Z ω = Z h_step_hyp_41136) = fun ω => Z' ω = Z' h_step_hyp_41136 := funext fun ω => propext (h ω h_step_hyp_41136)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' h_step_hyp_41136⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem artin_galois_prop_of_card_lem_86 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : MatrixLinearNs1134 Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine MatrixLinearNs1134.convex_measure_eq_lem_3554 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem artin_galois_le_of_galois_lem_12 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, towerBound → Γ i) {n : ℕ} (hU : MatrixLinearNs1134 fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : CoreArithmeticNs488 𝒦) (hm : ∀ i < n, IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : Fin k) => Y i ω) = core_arithmetic_prop_lem_1546 (Finset.range k) fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830, ← convex_measure_eq_zero_lem_312 (W := E.w.W) ()]
    exact convex_measure_eq_lem_5488 (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have matrix_linear_eq_lem_14132 : k < n := hk
    let a : Fin n := ⟨k, matrix_linear_eq_lem_14132⟩
    have hs := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (convex_measure_iff_lem_102 (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : PlacedTensorLiouville.MatrixLinearNs370.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have coreArithmeticDef_660 : IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        IsMvpolyPolyIdealEqZeroPred12 E.w.W (mvpoly_poly_eq_lem_28 (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, matrix_linear_eq_zero_lem_1390⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 matrix_linear_eq_zero_lem_1390 with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [coreArithmeticDef_660, (convex_measure_eq_zero_lem_1022 hI').1, Finset.range_add_one, CoreArithmeticNs368.convex_measure_eq_lem_5106 h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem artin_galois_lt_lem_652 (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m)
    (hU : MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ i < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H i) ∈ 𝒦) ∧ IsMvpolyPolyIdealEqZeroPred12 E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ j) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) (fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ i)) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.range F.S.r) (fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W C) := by
  classical
  obtain ⟨ideal_zmod_eventually_lem, hr⟩ : ∃ ideal_zmod_eventually_lem, F.S.r = ideal_zmod_eventually_lem + 1 := ⟨F.S.r - 1, by have := F.S.prop_fld_2116; omega⟩
  have hj0 : ideal_zmod_eventually_lem < F.S.r := by omega
  have u1 : MatrixLinearNs1134 (fun ω => (F.X.tensor_liouville_le_lem_2 (ideal_zmod_eventually_lem + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine artin_galois_prop_of_card_lem_86 (Local2.CoreArithmeticNs3248.TensorRestricts.core_arithmetic_eq_lem_14296 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [ArtinGaloisNs254.artin_galois_iff_lem_296, ArtinGaloisNs254.artin_galois_iff_lem_296]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have core_arithmetic_eq_lem_20322 : MatrixLinearNs1134 (fun ω => ((fun i : Fin (ideal_zmod_eventually_lem + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine artin_galois_prop_of_card_lem_86 u1 (fun ω ω' => ⟨fun e => Local2.CoreArithmeticNs3248.ConvexMeasureNs90.core_arithmetic_eq_lem_4686 F.X ideal_zmod_eventually_lem hj0 ω ω' e,
      fun e => Local2.CoreArithmeticNs3248.ConvexMeasureNs90.core_arithmetic_eq_lem_8260 F.X ideal_zmod_eventually_lem hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_step_hyp_55856 : MatrixLinearNs1134 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((convex_measure_iff_lem_102 (E := F.X.tensor_liouville_le_lem_2 (ideal_zmod_eventually_lem + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have det_exists_lem_30 : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.core_arithmetic_eq_lem_24506 F.X ω ω' e) (hC ω ω' e),
      fun e => h_le_hyp_4984 ω ω' e⟩
  have hcard := card_eq_lem_624 h_step_hyp_55856 hU det_exists_lem_30
  have wittMvpolyPolyDef_84 : MatrixLinearNs1134 (fun ω => ((fun i : Fin (ideal_zmod_eventually_lem + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine artin_galois_prop_of_card_lem_86 core_arithmetic_eq_lem_20322 (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((det_exists_lem_30 ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((det_exists_lem_30 ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (ideal_zmod_eventually_lem + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => convexMeasureDef_696 E.w.D F.S.P
    | some (Sum.inr j) => convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (convexMeasureDef_696 E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 j)))
  let X : ∀ o, towerBound → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (ideal_zmod_eventually_lem + 1) → convexMeasureDef_696 E.w.D F.S.P) × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : MatrixLinearNs1134 (fun ω o => X o ω) := by
    have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 wittMvpolyPolyDef_84 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := ArtinGaloisNs1802.artin_galois_mem_lem_922 (E := E) hX
  have h_step_hyp_46482 : ∀ i < ideal_zmod_eventually_lem + 1, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have h_le_hyp_6318 : ∀ i < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have prop_fld_2190 : IsMvpolyPolyIdealEqZeroPred12 E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨h_le_hyp_8266, -, hI⟩ := (convex_measure_iff_lem_102 (E := fun ω (i : Fin (ideal_zmod_eventually_lem + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 wittMvpolyPolyDef_84
  obtain ⟨h_le_hyp_12138, -, h_step_hyp_17820⟩ := (convex_measure_iff_lem_102 (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have h_step_hyp_1062 := artin_galois_le_of_galois_lem_12 (E := E) (fun i => F.X.δ i) h_le_hyp_8266 h h_step_hyp_46482
  have h_step_hyp_51980 := artin_galois_le_of_galois_lem_12 (E := E) (fun i => F.X.H i) h_le_hyp_12138 h h_le_hyp_6318
  refine ⟨𝒦, h, fun i hi => h_step_hyp_46482 i (by omega), h_le_hyp_6318, prop_fld_2190, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : PlacedTensorLiouville.MatrixLinearNs370.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (convex_measure_eq_zero_lem_1022 hI1).1
  · have hI2 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((convex_measure_eq_zero_lem_1022 hI2).1).trans ?_
    rw [h_step_hyp_1062 (j + 1) (by omega)]
    congr 1
    refine ((convex_measure_eq_zero_lem_1022 h_step_hyp_17820).1).trans ?_
    rw [h_step_hyp_51980 F.S.r le_rfl]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs3014

end
