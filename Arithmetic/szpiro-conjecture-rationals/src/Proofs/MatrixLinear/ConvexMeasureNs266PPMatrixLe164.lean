module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExists
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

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
  Finset.sup_mono_fun fun i _ => abs_le_lem_1920 _ (h i)

theorem matrix_le_lem_28 (v : ρ → R) (U : M.Sub Unit) : U.suppSumDef v ≤ U.pow ρ :=
  (Sub.matrix_le_lem_6 _ (matrix_mem_lem_262 U).ge).trans (sum_le_of_matrix_lem_28 _ U)

theorem core_arithmetic_le_of_matrix_lem_36 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    submodule_abs_le_of_matrix_lem v U ≤ V.pow ρ := Finset.sup_le fun i _ => (abs_le_lem_1920 _ (h i)).trans (matrix_le_lem_28 _ V)

theorem matrix_eq_lem_2164 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : submodule_abs_le_of_matrix_lem (Matrix.fromCols v 1) U = submodule_abs_le_of_matrix_lem v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (matrix_le_lem_164 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (matrix_le_lem_28 _ _).trans le_sup_right
  · exact matrix_le_lem_164 (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => matrix_le_lem_164 (Matrix.fromCols v 1) U (.inr j)
      (matrix_linear_iff_lem_1240.2 ⟨x j, h j ▸ submodule_iff_lem_6.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem sum_le_of_matrix_lem_18 {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toCoreArithmeticNs170.Sub Unit) {V : κ → M.toCoreArithmeticNs170.Sub Unit} {B : M.toCoreArithmeticNs170.Sub ρ}
    (h : ∀ i, (V i).suppSumDef (fun j => v j i) ≤ B) : M.rel (submodule_abs_le_of_matrix_lem v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold submodule_abs_le_of_matrix_lem
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.convex_measure_eq_zero_lem_766 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.core_arithmetic_le_lem_324 _ _ B)).trans
      (add_le_add ((M.convex_measure_le_lem_3936 _ (h i)).trans (M.convex_measure_le_of_mono_lem _ _ _)) ih)

theorem matrix_linear_prop_of_matrix_lem_88 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v U) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v V) ≤ ∑ i, (ConvexMeasureNs826.matrixLinearDef_900 (U i) - ConvexMeasureNs826.matrixLinearDef_900 (V i)) := by
  simp only [← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (h _), ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (matrix_linear_le_lem_10 v h)]
  rw [← ENNReal.toReal_sum fun i _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)
    (sum_le_of_matrix_lem_18 M.toCoreArithmeticNs3730 v U (matrix_le_lem_164 v V))

section Closed
variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem matrix_linear_ne_lem_10 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.tensorPower φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ρ))).2 (T.convex_measure_le_lem_2076 ho _)

theorem core_arithmetic_le_lem_2394 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.coeffAbsSumDef S φ ≤ T.coeffAbsSumDef S' φ :=
  ENNReal.toReal_mono (matrix_linear_ne_lem_10 ho φ) (T.convex_measure_le_lem_2076 le _)

theorem matrix_linear_le_lem_2200 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) ≤ T.artinGaloisDef_56 (T.IsAbsExistsPred10 S') := by
  refine le_of_tendsto_of_tendsto (Closed2.tendsto_le_lem_8 hS (le.trans ho)).2.2 (Closed2.tendsto_le_lem_8 hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (core_arithmetic_le_lem_2394 ho le φ) hφ

theorem mono_card_le_lem_4 : T.artinGaloisDef_56 (T.IsAbsExistsPred10 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed2.convex_measure_le_lem_1360 Closed2.convex_measure_le_lem_3976 Closed2.card_eq_zero_lem_52.1 le_rfl) (Closed2.tendsto_le_lem_8 Closed2.convex_measure_le_lem_3976 le_rfl).2.1,
    Closed2.card_eq_zero_lem_52.2]

theorem mono_eq_lem_106 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.coeffAbsSumDef S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.coeffAbsSumDef S 0 = 0 := by
    rw [Closed2.coeffAbsSumDef, Closed2.convex_measure_mem_lem_46 Closed2.convex_measure_le_lem_3976, T.convex_measure_eq_zero_lem_766 ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (Closed2.convex_le_lem_4 hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem sum_le_of_matrix_lem_10 (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.ConvexMeasureNs26 (U i)) (hV : ∀ i, T.ConvexMeasureNs26 (V i))
    (h : ∀ i, V i ≤ U i) :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v U)) - T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v V)) ≤ ∑ i, (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.ConvexMeasureNs26 (U i)) → submodule_abs_le_of_matrix_lem v U ≤ T.o.pow ρ :=
    fun hU => core_arithmetic_le_of_matrix_lem_36 v fun i => (hU i).2.1.trans (matrix_mem_lem_262 _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.ConvexMeasureNs26 (U i)) →
      Tendsto (fun φ => T.coeffAbsSumDef (submodule_abs_le_of_matrix_lem v U) φ / φ) atTop (𝓝 (T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v U)))) :=
    fun hU => (Closed2.tendsto_le_lem_8 (Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (matrix_linear_ne_lem_10 (hU i).2.1 1) (T.convex_measure_le_lem_2076 (h i) _)))
  have coreArithmeticDef_804 : T.rel (submodule_abs_le_of_matrix_lem v U) (T.coreArithmeticDef_804 φ (submodule_abs_le_of_matrix_lem v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.artinGaloisDef_56 (U i) - T.artinGaloisDef_56 (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (sum_le_of_matrix_lem_18 T.toCoreArithmeticNs3730 v U (V := fun i => T.coreArithmeticDef_804 φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := matrix_mem_lem_262 T.o ▸ Closed2.convex_measure_le_lem_3976
      simp only [Closed2.coreArithmeticDef_804, Closed2.convex_measure_eq_lem_7308 φ hC, matrix_mem_lem_262]
      exact (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).trans_le (sup_le_sup (matrix_le_lem_164 v V i) (matrix_le_lem_28 _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).convex_measure_le_lem_4302 (hV i) hφ.le
  have det_eq_lem_342 := T.convex_measure_le_lem_2974 (submodule_abs_le_of_matrix_lem v U) (T.coreArithmeticDef_804 φ (submodule_abs_le_of_matrix_lem v V)) (T.tensorPower φ (T.o.pow ρ))
  rw [Closed2.coreArithmeticDef_804, T.matrix_linear_eq_lem_12718] at det_eq_lem_342
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, matrix_linear_ne_lem_10 (o hV) φ⟩)
    (det_eq_lem_342.trans (add_le_add coreArithmeticDef_804 le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (matrix_linear_ne_lem_10 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end PlacedTensorLiouville.ConvexMeasureNs266
