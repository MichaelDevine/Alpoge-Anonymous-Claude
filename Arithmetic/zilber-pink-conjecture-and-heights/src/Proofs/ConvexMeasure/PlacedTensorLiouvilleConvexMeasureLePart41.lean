module
public import Proofs.WittSubspace.PlacedTensorLiouvilleClosed2
import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convex_measure_le_lem_3976 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
theorem convex_measure_le_lem_3230 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.coreArithmeticDef_804 φ S') : S ≤ S' :=
  CoreArithmeticNs3168.convex_measure_le_lem_3230 hS hS' h
theorem convex_measure_mem_lem_46 (hS : S ∈ T.C ι) : T.tensorPower 0 S = S :=
  CoreArithmeticNs3168.convex_measure_mem_lem_22 (T.submodule_lt_lem_10 0 S hS) hS fun φ => by
    rw [CoreArithmeticNs3168.convex_measure_le_lem_918 0 φ hS, CoreArithmeticNs3168.core_arithmetic_eq_lem_2536 (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS), sub_zero]
theorem core_arithmetic_eq_lem_15122 (s t : ℝ) (hS : S ∈ T.C ι) : T.tensorPower (s + t) S = T.tensorPower s (T.tensorPower t S) :=
  CoreArithmeticNs3168.convex_measure_mem_lem_22 (T.submodule_lt_lem_10 _ S hS) (T.submodule_lt_lem_10 s _ (T.submodule_lt_lem_10 t S hS)) fun φ => by
    rw [CoreArithmeticNs3168.convex_measure_le_lem_918 (s + t) φ hS, CoreArithmeticNs3168.convex_measure_le_lem_918 s φ (T.submodule_lt_lem_10 t S hS), CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS,
      CoreArithmeticNs3168.core_arithmetic_mem_lem_94 s t (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS), sub_sub]
private theorem convex_measure_eq_lem_6156 (t : ℝ) (hS : S ∈ T.C ι) : T.tensorPower (-t) (T.tensorPower t S) = S := by
  rw [← core_arithmetic_eq_lem_15122 _ _ hS, neg_add_cancel, convex_measure_mem_lem_46 hS]
private theorem abs_iff_lem_108 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.tensorPower t S ≤ T.tensorPower t S' :=
  convex_measure_le_lem_3230 (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS') fun n => by
    rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS']
    exact ((CoreArithmeticNs3168.core_arithmetic_le_lem_3282 (n : ℝ) _).trans (CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS).le).trans <|
      CoreArithmeticNs3168.core_arithmetic_le_lem_2066 t (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS) (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS') (CoreArithmeticNs3168.core_arithmetic_le_lem_600 _ h)
theorem submodule_abs_le_lem_32 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t S ≤ T.tensorPower t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, abs_iff_lem_108 t hS hS'⟩
  have := abs_iff_lem_108 (-t) (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS') h
  rwa [convex_measure_eq_lem_6156 t hS, convex_measure_eq_lem_6156 t hS'] at this
theorem convex_measure_le_lem_3892 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.tensorPower t S ≤ T.tensorPower s S := by
  rw [show t = s + (t - s) by ring, core_arithmetic_eq_lem_15122 s _ hS]
  exact abs_iff_lem_108 s (T.submodule_lt_lem_10 _ S hS) hS (T.polynomial_rings_le_lem_388 _ (sub_nonneg.2 h) S hS)
private theorem convex_measure_iff_lem_198 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t S ≤ S' ↔ S ≤ T.tensorPower (-t) S' := by
  rw [← submodule_abs_le_lem_32 (-t) (T.submodule_lt_lem_10 t S hS) hS', convex_measure_eq_lem_6156 t hS]
private theorem convex_measure_iff_lem_294 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.tensorPower t S' ↔ T.tensorPower (-t) S ≤ S' := by
  rw [← submodule_abs_le_lem_32 (-t) hS (T.submodule_lt_lem_10 t S' hS'), convex_measure_eq_lem_6156 t hS']
theorem convex_measure_mem_lem_446 (t : ℝ) : T.tensorPower t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((convex_measure_iff_lem_198 t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem convex_measure_eq_lem_2176 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t (S ⊔ S') = T.tensorPower t S ⊔ T.tensorPower t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS')
  exact le_antisymm
    ((convex_measure_iff_lem_198 t h h').2 (sup_le ((convex_measure_iff_lem_198 t hS h').1 le_sup_left) ((convex_measure_iff_lem_198 t hS' h').1 le_sup_right)))
    (sup_le (abs_iff_lem_108 t hS h le_sup_left) (abs_iff_lem_108 t hS' h le_sup_right))
theorem convex_measure_eq_lem_2640 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t (S ⊓ S') = T.tensorPower t S ⊓ T.tensorPower t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS')
  exact le_antisymm (le_inf (abs_iff_lem_108 t h hS inf_le_left) (abs_iff_lem_108 t h hS' inf_le_right))
    ((convex_measure_iff_lem_294 t h' h).2 (le_inf ((convex_measure_iff_lem_294 t h' hS).1 inf_le_left) ((convex_measure_iff_lem_294 t h' hS').1 inf_le_right)))
theorem convex_measure_eq_of_matrix_lem_154 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.tensorPower t (S.map g) = (T.tensorPower t S).map g := by
  have hg := T.matrix_mem_fld_2 g S hS
  refine CoreArithmeticNs3168.convex_measure_mem_lem_22 (T.submodule_lt_lem_10 t _ hg) (T.matrix_mem_fld_2 g _ (T.submodule_lt_lem_10 t S hS)) fun φ => ?_
  rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t φ hg, CoreArithmeticNs3168.core_arithmetic_eq_of_matrix_lem_350 (φ - t) g S,
    CoreArithmeticNs3168.core_arithmetic_eq_of_matrix_lem_558 t g (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS) (CoreArithmeticNs3168.core_arithmetic_mem_lem_100 _), CoreArithmeticNs3168.card_le_lem_38,
    ← CoreArithmeticNs3168.convex_measure_le_lem_918 t φ hS, CoreArithmeticNs3168.core_arithmetic_eq_of_matrix_lem_350 φ g (T.tensorPower t S)]
private theorem convex_measure_iff_of_matrix_lem_4 (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.tensorPower t A).tensorLiouvilleDef_10 g ↔ T.tensorPower (-t) X ≤ A.tensorLiouvilleDef_10 g := by
  rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, ← CoreArithmeticNs170.Sub.matrix_iff_lem_18, ← convex_measure_eq_of_matrix_lem_154 _ g hX, convex_measure_iff_lem_294 t (T.matrix_mem_fld_2 g X hX) hA]
theorem convex_measure_eq_of_matrix_lem_60 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.tensorPower t (S ⊓ B.tensorLiouvilleDef_10 g) = T.tensorPower t S ⊓ (T.tensorPower t B).tensorLiouvilleDef_10 g := by
  have hL := T.convex_measure_prop_of_matrix_lem_4 g S hS B hB
  have hR := T.convex_measure_prop_of_matrix_lem_4 g _ (T.submodule_lt_lem_10 t S hS) _ (T.submodule_lt_lem_10 t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, convex_measure_iff_of_matrix_lem_4 t g (T.submodule_lt_lem_10 t _ hL) hB, convex_measure_eq_lem_6156 t hL]
    exact ⟨abs_iff_lem_108 t hL hS inf_le_left, inf_le_right⟩
  · rw [convex_measure_iff_lem_294 t hR hL, le_inf_iff, ← convex_measure_iff_of_matrix_lem_4 t g hR hB]
    exact ⟨(convex_measure_iff_lem_294 t hR hS).1 inf_le_left, inf_le_right⟩
theorem convex_measure_eq_lem_2482 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.tensorPower t (S.convex_measure_eq_lem_4092 B) = (T.tensorPower t S).convex_measure_eq_lem_4092 (T.tensorPower t B) := by
  have hL := T.prop_fld_1370 S hS B hB
  have hR := T.prop_fld_1370 _ (T.submodule_lt_lem_10 t S hS) _ (T.submodule_lt_lem_10 t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.tensorPower t A).convex_measure_eq_lem_4092 (T.tensorPower t B') ↔ T.tensorPower (-t) X ≤ A.convex_measure_eq_lem_4092 B') := by
    intro X hX A B' hA hB'
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, le_inf_iff, le_inf_iff, convex_measure_iff_of_matrix_lem_4 t _ hX hA, convex_measure_iff_of_matrix_lem_4 t _ hX hB']
  refine le_antisymm ((key (T.submodule_lt_lem_10 t _ hL) hS hB).2 (convex_measure_eq_lem_6156 t hL).le) ?_
  exact (convex_measure_iff_lem_294 t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem matrix_mem_lem_262 (n : T.Sub Unit) : n.pow Unit = n := CoreArithmeticNs170.Sub.matrix_mem_lem_262 n
private theorem convex_measure_mem_lem_8 {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem convex_measure_eq_lem_6650 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.tensorPower t (s.sup A) = s.sup fun j => T.tensorPower t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact convex_measure_mem_lem_446 t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, convex_measure_eq_lem_2176 t (h j) (convex_measure_mem_lem_8 s h), ih]
theorem convex_measure_mem_of_matrix_lem_4 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V ∈ T.C ι :=
  convex_measure_mem_lem_8 _ fun i => T.matrix_mem_fld_2 _ _ (h i)
theorem convex_measure_eq_of_matrix_lem_144 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.tensorPower t (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => T.tensorPower t (V i) := by
  unfold CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem
  rw [convex_measure_eq_lem_6650 t Finset.univ (A := fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (V i)) fun i =>
    T.matrix_mem_fld_2 _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => convex_measure_eq_of_matrix_lem_154 t _ (h i)
private theorem ideal_eq_lem_100 [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [CoreArithmeticNs170.Sub.submodule_le_lem_2]
    refine CoreArithmeticNs170.Sub.core_arithmetic_le_of_matrix_sum_lem (fun j => IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => CoreArithmeticNs170.Sub.suppSumDef (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, IsCoreArithmeticExistsPred526, Matrix.one_apply]
  · have := CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at this
theorem witt_subspace_mem_of_witt_lem {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact ideal_eq_lem_100 (ι := ι) n ▸ convex_measure_mem_of_matrix_lem_4 1 fun _ => h
theorem convex_measure_mem_lem_88 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toConvexMeasureNs1682.witt_subspace_mem_of_witt_lem h
theorem convex_measure_eq_lem_7308 (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.tensorPower t (n.pow ι) = (T.tensorPower t n).pow ι := by
  classical
  rw [ideal_eq_lem_100, convex_measure_eq_of_matrix_lem_144 t 1 fun _ => h, ideal_eq_lem_100]
theorem tendsto_mem_lem_8 (t : ℝ) (hS : S ∈ T.L ι) : T.tensorPower t S ∈ T.L ι := CoreArithmeticNs3168.tendsto_mem_lem_8 t hS
private theorem convex_measure_prop_lem_246 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.coreArithmeticDef_804 φ S) (T.coreArithmeticDef_804 φ S') := by
  rw [CoreArithmeticNs3168.core_arithmetic_prop_lem_2314 hS hS']
  exact (CoreArithmeticNs3168.core_arithmetic_eq_of_mono_lem_16 S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem convex_measure_eq_lem_4098 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.tensorPower t S) (T.tensorPower t S') = T.rel S S' := by
  rw [convex_measure_prop_lem_246 (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS'), convex_measure_prop_lem_246 hS hS']
  simp_rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS, CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS',
    CoreArithmeticNs3168.matrix_mem_lem_190 t (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS) (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.coreArithmeticDef_804 φ S) (T.coreArithmeticDef_804 φ S'))
theorem card_eq_lem_554 (t : ℝ) (hS : S ∈ T.L ι) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.tensorPower t S) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - t * Fintype.card ι := by
  rw [CoreArithmeticNs3168.core_arithmetic_mem_lem_362 t hS, ConvexMeasureNs1682.card_abs_eq_lem_18]
  ring
theorem convex_measure_iff_lem_172 (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, CoreArithmeticNs3168.core_arithmetic_mem_lem_132 hS⟩
theorem tendsto_ne_lem_8 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := CoreArithmeticNs3168.tendsto_ne_lem_8 hS
theorem convex_measure_eq_lem_4834 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.IsArtinGaloisLtPred2 S S' = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' :=
  (ConvexMeasureNs1682.matrix_eq_zero_lem_186 ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem tendsto_eq_lem_68 (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.coreArithmeticDef_804 φ S)) atTop (𝓝 (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S)) := by
  have e : ∀ φ : ℝ, T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.coreArithmeticDef_804 φ S) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S + (T.rel (T.coreArithmeticDef_804 φ S) S).toReal := fun φ => by
    have := convex_measure_eq_lem_4834 (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 φ (T.prop_fld_1106 ι hS)) hS
    rw [IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 (CoreArithmeticNs3168.core_arithmetic_le_lem_3282 φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.coreArithmeticDef_804 φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.convex_measure_le_lem_2880 (T.tensorPower φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S)
theorem tendsto_eq_lem_586 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.coreArithmeticDef_804 φ S) (T.coreArithmeticDef_804 φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [convex_measure_prop_lem_246 hS hS']
  exact tendsto_atTop_iSup (CoreArithmeticNs3168.core_arithmetic_eq_of_mono_lem_16 S S')
private theorem convex_measure_eq_lem_1102 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (core_arithmetic_le_lem_5908 : T.rel S' D ≠ ∞) : T.IsArtinGaloisLtPred2 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.prop_fld_2318] at e
  rw [T.prop_fld_2318, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at core_arithmetic_le_lem_5908
  rw [IsArtinGaloisLtPred2, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add core_arithmetic_le_lem_5908.1 core_arithmetic_le_lem_5908.2]
  ring
theorem convex_measure_eq_lem_7180 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.IsArtinGaloisLtPred2 S U = T.IsArtinGaloisLtPred2 S S' + T.IsArtinGaloisLtPred2 S' U := by
  have det_eq_lem_342 : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.convex_measure_le_lem_2974 _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.prop_fld_2318]
    exact det_eq_lem_342 h₂ (by rw [T.prop_fld_2318]; exact det_eq_lem_342 h₁ h₃)
  have IsZmodEqPred32 : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have matrix_linear_eq_lem_1834 : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [convex_measure_eq_lem_1102 IsZmodEqPred32 matrix_linear_eq_lem_1834 (det_eq_lem_342 h₁ f') (det_eq_lem_342 h₄ f'), convex_measure_eq_lem_1102 IsZmodEqPred32 inf_le_left (det_eq_lem_342 h₁ f') f',
    convex_measure_eq_lem_1102 inf_le_left matrix_linear_eq_lem_1834 f' (det_eq_lem_342 h₄ f')]
  ring
theorem tendsto_eq_lem_182 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.CoreArithmeticNs2624 (Set.range A) (T.IsWittSubspaceExistsPred284 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.coreArithmeticDef_804 φ (T.IsWittSubspaceExistsPred284 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := CoreArithmeticNs3168.tendsto_exists_lem_34 hA anti
  exact CoreArithmeticNs3168.core_arithmetic_exists_lem_1348 h ▸ ⟨h, lim⟩
theorem tendsto_eq_of_mono_lem_4 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.ConvexMeasureNs488 (Set.range A) (T.IsWittSubspaceExistsPred (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.IsWittSubspaceExistsPred (Set.range A)) (T.coreArithmeticDef_804 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := CoreArithmeticNs3168.tendsto_exists_of_mono_lem_2 hA mono hU le
  exact CoreArithmeticNs3168.core_arithmetic_exists_lem_272 h ▸ ⟨h, lim⟩
end Closed2

end PlacedTensorLiouville
