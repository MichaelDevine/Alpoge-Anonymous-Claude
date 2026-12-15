module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs266
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem matrix_le_lem_164 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).suppSumDef (fun j => v j i) ≤ submodule_abs_le_of_matrix_lem v U :=
  Finset.le_sup (f := fun i => (U i).suppSumDef fun j => v j i) (Finset.mem_univ i)

theorem matrix_linear_le_lem_10 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : submodule_abs_le_of_matrix_lem v U ≤ submodule_abs_le_of_matrix_lem v V :=
  Finset.sup_mono_fun fun i _ => CoreArithmeticNs170.Sub.abs_le_lem_1920 _ (h i)

theorem matrix_le_lem_28 (v : ρ → R) (U : M.Sub Unit) : U.suppSumDef v ≤ U.pow ρ := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
  exact CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun i => U.1.smul_mem (v i) hw

theorem core_arithmetic_le_of_matrix_lem_36 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    submodule_abs_le_of_matrix_lem v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (matrix_le_lem_28 _ _).trans (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (h i))

theorem matrix_eq_lem_2164 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : submodule_abs_le_of_matrix_lem (Matrix.fromCols v 1) U = submodule_abs_le_of_matrix_lem v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) fun _ => V := by
    refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (matrix_le_lem_164 (1 : Matrix ρ ρ R) (fun _ => V) j)
      (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨x j, CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using matrix_le_lem_164 v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact matrix_le_lem_28 _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using matrix_le_lem_164 (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using matrix_le_lem_164 (Matrix.fromCols v 1) U (.inr j)
end PP

theorem sum_le_of_matrix_lem_18 {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toCoreArithmeticNs170.Sub Unit) {V : κ → M.toCoreArithmeticNs170.Sub Unit} {B : M.toCoreArithmeticNs170.Sub ρ}
    (h : ∀ i, (V i).suppSumDef (fun j => v j i) ≤ B) : M.rel (submodule_abs_le_of_matrix_lem v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).suppSumDef fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.convex_measure_eq_zero_lem_766 bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.core_arithmetic_le_lem_324 _ _ _).trans (add_le_add ?_ ih))
    exact (M.convex_measure_le_lem_3936 _ (h a)).trans (M.convex_measure_le_of_mono_lem _ _ _)

theorem matrix_linear_prop_of_matrix_lem_88 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v U) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v V) ≤ ∑ i, (ConvexMeasureNs826.matrixLinearDef_900 (U i) - ConvexMeasureNs826.matrixLinearDef_900 (V i)) := by
  have key := sum_le_of_matrix_lem_18 M.toCoreArithmeticNs3730 v U (V := V) (B := submodule_abs_le_of_matrix_lem v V) fun i => matrix_le_lem_164 v V i
  rw [← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (matrix_linear_le_lem_10 v h), ← Finset.sum_congr rfl fun i _ => ConvexMeasureNs826.core_arithmetic_le_lem_3296 (h i),
    ← ENNReal.toReal_sum fun i _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) key

section Closed
variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem matrix_linear_ne_lem_10 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.tensorPower φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ρ))).2 (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 ho _)

theorem core_arithmetic_le_lem_2394 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.coeffAbsSumDef S φ ≤ T.coeffAbsSumDef S' φ :=
  ENNReal.toReal_mono (matrix_linear_ne_lem_10 ho φ) (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 le _)

theorem matrix_linear_le_lem_2200 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) ≤ T.artinGaloisDef_56 (T.IsAbsExistsPred10 S') := by
  obtain ⟨hp, hle, -⟩ := Closed2.tendsto_le_lem_8 hS' ho
  exact core_arithmetic_le_lem_2394 hp.2.1 (Closed2.convex_measure_le_lem_1360 hS hp (le.trans hle)) 1

theorem mono_card_le_lem_4 : T.artinGaloisDef_56 (T.IsAbsExistsPred10 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed2.convex_measure_le_lem_1360 Closed2.convex_measure_le_lem_3976 Closed2.card_eq_zero_lem_52.1 le_rfl) (Closed2.tendsto_le_lem_8 Closed2.convex_measure_le_lem_3976 le_rfl).2.1]
  exact Closed2.card_eq_zero_lem_52.2

theorem mono_eq_lem_106 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.coeffAbsSumDef S φ / φ) (Set.Ioi 0) := by
  have h0 : T.coeffAbsSumDef S 0 = 0 := by
    rw [Closed2.coeffAbsSumDef, Closed2.convex_measure_mem_lem_46 Closed2.convex_measure_le_lem_3976, T.convex_measure_eq_zero_lem_766 ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (Closed2.convex_le_lem_4 hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem sum_le_of_matrix_lem_10 (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.ConvexMeasureNs26 (U i)) (hV : ∀ i, T.ConvexMeasureNs26 (V i))
    (h : ∀ i, V i ≤ U i) :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v U)) - T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v V)) ≤ ∑ i, (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i)) := by
  have h_sum_hyp_354 : T.o.pow Unit = T.o := Closed2.matrix_mem_lem_262 _
  have h_step_hyp_12022 : T.o ∈ T.C Unit := by simpa [h_sum_hyp_354] using Closed2.convex_measure_le_lem_3976 (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.ConvexMeasureNs26 (W i)) → submodule_abs_le_of_matrix_lem v W ∈ T.C ρ ∧ submodule_abs_le_of_matrix_lem v W ≤ T.o.pow ρ :=
    fun W hW => ⟨Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => (hW i).1, core_arithmetic_le_of_matrix_lem_36 v fun i => (hW i).2.1.trans h_sum_hyp_354.le⟩
  have d (i) : 0 ≤ T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i) := sub_nonneg.2 (core_arithmetic_le_lem_2394 (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.coeffAbsSumDef (submodule_abs_le_of_matrix_lem v U) φ ≤ φ * ∑ i, (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i)) + T.coeffAbsSumDef (submodule_abs_le_of_matrix_lem v V) φ := by
    have hcol (i) : (T.coreArithmeticDef_804 φ (V i)).suppSumDef (fun j => v j i) ≤ T.tensorPower φ (T.o.pow ρ) ⊔ submodule_abs_le_of_matrix_lem v V := by
      rw [Closed2.coreArithmeticDef_804, CoreArithmeticNs170.Sub.suppSumDef, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, sup_comm]
      exact sup_le_sup ((matrix_le_lem_28 _ _).trans_eq (by rw [h_sum_hyp_354, Closed2.convex_measure_eq_lem_7308 φ h_step_hyp_12022])) (matrix_le_lem_164 v V i)
    have hi (i) : T.rel (U i) (T.coreArithmeticDef_804 φ (V i)) ≤ ENNReal.ofReal (φ * (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i))) := by
      have := (hU i).convex_measure_le_lem_4302 (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have det_eq_lem_342 := (T.toCoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _).trans (add_le_add ((sum_le_of_matrix_lem_18 T.toCoreArithmeticNs3730 v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.toCoreArithmeticNs3730.core_arithmetic_le_lem_3660 le_rfl (submodule_abs_le_of_matrix_lem v V)).le)
    have fin := matrix_linear_ne_lem_10 (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) det_eq_lem_342).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (Closed2.tendsto_le_lem_8 (mem U hU).1 (mem U hU).2).2.2
    ((Closed2.tendsto_le_lem_8 (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end PlacedTensorLiouville.ConvexMeasureNs266
