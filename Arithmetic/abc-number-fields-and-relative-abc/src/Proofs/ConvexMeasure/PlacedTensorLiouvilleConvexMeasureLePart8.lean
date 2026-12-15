module

public import Proofs.WittSubspace.PlacedTensorLiouvilleClosed2
import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticLe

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
    rw [CoreArithmeticNs3168.convex_measure_le_lem_918 _ φ hS, CoreArithmeticNs3168.convex_measure_le_lem_918 s φ (T.submodule_lt_lem_10 t S hS), CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS,
      CoreArithmeticNs3168.core_arithmetic_mem_lem_94 s t (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS), sub_sub]
private theorem convex_measure_eq_lem_6156 (t : ℝ) (hS : S ∈ T.C ι) : T.tensorPower (-t) (T.tensorPower t S) = S := by
  rw [← core_arithmetic_eq_lem_15122 _ _ hS, neg_add_cancel, convex_measure_mem_lem_46 hS]
private theorem convex_measure_le_lem_774 (t : ℝ) (hS : S ∈ T.C ι) : T.tensorPower t (T.tensorPower (-t) S) = S := by
  rw [← core_arithmetic_eq_lem_15122 _ _ hS, add_neg_cancel, convex_measure_mem_lem_46 hS]
private theorem abs_iff_lem_108 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.tensorPower t S ≤ T.tensorPower t S' :=
  convex_measure_le_lem_3230 (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS') fun n => (CoreArithmeticNs3168.core_arithmetic_le_lem_3282 n _).trans <| by
    rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS, CoreArithmeticNs3168.convex_measure_le_lem_918 t _ hS']
    exact CoreArithmeticNs3168.core_arithmetic_le_lem_2066 t (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS) (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS') (CoreArithmeticNs3168.core_arithmetic_le_lem_600 _ h)
theorem submodule_abs_le_lem_32 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t S ≤ T.tensorPower t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, abs_iff_lem_108 t hS hS'⟩
  simpa only [convex_measure_eq_lem_6156 t hS, convex_measure_eq_lem_6156 t hS'] using abs_iff_lem_108 (-t) (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS') h
private theorem convex_measure_iff_lem_198 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t S ≤ S' ↔ S ≤ T.tensorPower (-t) S' := by
  rw [← submodule_abs_le_lem_32 t hS (T.submodule_lt_lem_10 _ S' hS'), convex_measure_le_lem_774 t hS']
private theorem convex_measure_iff_lem_294 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.tensorPower t S' ↔ T.tensorPower (-t) S ≤ S' := by
  rw [← submodule_abs_le_lem_32 t (T.submodule_lt_lem_10 _ S hS) hS', convex_measure_le_lem_774 t hS]
theorem convex_measure_le_lem_3892 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.tensorPower t S ≤ T.tensorPower s S := by
  rw [← sub_add_cancel t s, core_arithmetic_eq_lem_15122 _ _ hS]
  exact T.polynomial_rings_le_lem_388 _ (sub_nonneg.2 h) _ (T.submodule_lt_lem_10 s S hS)
theorem convex_measure_mem_lem_446 (t : ℝ) : T.tensorPower t (⊥ : T.Sub ι) = ⊥ :=
  CoreArithmeticNs3168.convex_measure_mem_lem_22 (T.submodule_lt_lem_10 t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t φ (T.bot_mem' ι), coreArithmeticDef_804, coreArithmeticDef_804, bot_sup_eq, bot_sup_eq, CoreArithmeticNs3168.card_le_lem_38]
theorem convex_measure_eq_lem_2176 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t (S ⊔ S') = T.tensorPower t S ⊔ T.tensorPower t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS')
  exact le_antisymm
    ((convex_measure_iff_lem_198 t hs ht).2 (sup_le ((convex_measure_iff_lem_198 t hS ht).1 le_sup_left) ((convex_measure_iff_lem_198 t hS' ht).1 le_sup_right)))
    (sup_le (abs_iff_lem_108 t hS hs le_sup_left) (abs_iff_lem_108 t hS' hs le_sup_right))
theorem convex_measure_eq_lem_2640 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.tensorPower t (S ⊓ S') = T.tensorPower t S ⊓ T.tensorPower t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS')
  exact le_antisymm (le_inf (abs_iff_lem_108 t hs hS inf_le_left) (abs_iff_lem_108 t hs hS' inf_le_right))
    ((convex_measure_iff_lem_294 t ht hs).2 (le_inf ((convex_measure_iff_lem_294 t ht hS).1 inf_le_left) ((convex_measure_iff_lem_294 t ht hS').1 inf_le_right)))
theorem convex_measure_eq_of_matrix_lem_154 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.tensorPower t (S.map g) = (T.tensorPower t S).map g := by
  have hg := T.matrix_mem_fld_2 g S hS
  refine CoreArithmeticNs3168.convex_measure_mem_lem_22 (T.submodule_lt_lem_10 t _ hg) (T.matrix_mem_fld_2 g _ (T.submodule_lt_lem_10 t S hS)) fun φ => ?_
  rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t φ hg, CoreArithmeticNs3168.core_arithmetic_eq_of_matrix_lem_350, CoreArithmeticNs3168.core_arithmetic_eq_of_matrix_lem_558 t g (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS) (CoreArithmeticNs3168.core_arithmetic_mem_lem_100 _), CoreArithmeticNs3168.card_le_lem_38,
    CoreArithmeticNs3168.core_arithmetic_eq_of_matrix_lem_350, CoreArithmeticNs3168.convex_measure_le_lem_918 t φ hS]
theorem convex_measure_eq_of_matrix_lem_60 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.tensorPower t (S ⊓ B.tensorLiouvilleDef_10 g) = T.tensorPower t S ⊓ (T.tensorPower t B).tensorLiouvilleDef_10 g := by
  have hs := T.convex_measure_prop_of_matrix_lem_4 g S hS B hB
  have ht := T.convex_measure_prop_of_matrix_lem_4 g _ (T.submodule_lt_lem_10 t S hS) _ (T.submodule_lt_lem_10 t B hB)
  refine le_antisymm (le_inf (abs_iff_lem_108 t hs hS inf_le_left) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_))
    ((convex_measure_iff_lem_294 t ht hs).2 (le_inf ((convex_measure_iff_lem_294 t ht hS).1 inf_le_left) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_)))
  · rw [← convex_measure_eq_of_matrix_lem_154 t g hs]
    exact abs_iff_lem_108 t (T.matrix_mem_fld_2 g _ hs) hB (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right)
  · rw [← convex_measure_eq_of_matrix_lem_154 _ g ht]
    exact (convex_measure_iff_lem_294 t (T.matrix_mem_fld_2 g _ ht) hB).1 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right)
theorem convex_measure_eq_lem_2482 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.tensorPower t (S.convex_measure_eq_lem_4092 B) = (T.tensorPower t S).convex_measure_eq_lem_4092 (T.tensorPower t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.convex_measure_eq_lem_4092 Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_624, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, CoreArithmeticNs170.Sub.matrix_eq_lem]
  rw [e, e, convex_measure_eq_lem_2176 t (T.matrix_mem_fld_2 _ S hS) (T.matrix_mem_fld_2 _ B hB), convex_measure_eq_of_matrix_lem_154 t _ hS, convex_measure_eq_of_matrix_lem_154 t _ hB]
private theorem convex_measure_mem_lem_8 {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem convex_measure_eq_lem_6650 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.tensorPower t (s.sup A) = s.sup fun j => T.tensorPower t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact convex_measure_mem_lem_446 t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, convex_measure_eq_lem_2176 t (h j) (convex_measure_mem_lem_8 s h), ih]
private theorem convex_measure_eq_lem_2866 (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (matrixDef_76 ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_32.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 hx j))
    (CoreArithmeticNs170.Sub.core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (matrixDef_76 ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (matrixDef_76 ℤ fun _ : Unit => j).transpose n
theorem witt_subspace_mem_of_witt_lem {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [convex_measure_eq_lem_2866]
  exact convex_measure_mem_lem_8 _ fun _ => T.matrix_mem_fld_2 _ n h
theorem convex_measure_mem_lem_88 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := ConvexMeasureNs1682.witt_subspace_mem_of_witt_lem h
theorem convex_measure_eq_lem_7308 (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.tensorPower t (n.pow ι) = (T.tensorPower t n).pow ι := by
  rw [convex_measure_eq_lem_2866, convex_measure_eq_lem_2866, convex_measure_eq_lem_6650 t _ fun _ => T.matrix_mem_fld_2 _ n h]
  simp only [convex_measure_eq_of_matrix_lem_154 t _ h]
theorem matrix_mem_lem_262 (n : T.Sub Unit) : n.pow Unit = n := CoreArithmeticNs170.Sub.matrix_mem_lem_262 n
theorem convex_measure_mem_of_matrix_lem_4 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V ∈ T.C ι := convex_measure_mem_lem_8 _ fun i => T.matrix_mem_fld_2 _ _ (h i)
theorem convex_measure_eq_of_matrix_lem_144 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.tensorPower t (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => T.tensorPower t (V i) :=
  (convex_measure_eq_lem_6650 t _ fun i => T.matrix_mem_fld_2 _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => convex_measure_eq_of_matrix_lem_154 t _ (h i))
theorem tendsto_mem_lem_8 (t : ℝ) (hS : S ∈ T.L ι) : T.tensorPower t S ∈ T.L ι := CoreArithmeticNs3168.tendsto_mem_lem_8 t hS
private theorem tendsto_eq_lem_110 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.coreArithmeticDef_804 φ S) (T.coreArithmeticDef_804 φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := CoreArithmeticNs3168.core_arithmetic_eq_of_mono_lem_16 S S'
  rw [CoreArithmeticNs3168.core_arithmetic_prop_lem_2314 hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem convex_measure_eq_lem_4098 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.tensorPower t S) (T.tensorPower t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_eq_lem_110 (T.submodule_lt_lem_10 t S hS) (T.submodule_lt_lem_10 t S' hS'))
    (((tendsto_eq_lem_110 hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [CoreArithmeticNs3168.convex_measure_le_lem_918 t φ hS, CoreArithmeticNs3168.convex_measure_le_lem_918 t φ hS', CoreArithmeticNs3168.matrix_mem_lem_190 t (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS) (CoreArithmeticNs3168.core_arithmetic_le_lem_2632 _ hS'), sub_eq_add_neg]
  rfl
theorem card_eq_lem_554 (t : ℝ) (hS : S ∈ T.L ι) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.tensorPower t S) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - t * Fintype.card ι := by
  rw [CoreArithmeticNs3168.core_arithmetic_mem_lem_362 t hS, ConvexMeasureNs1682.card_abs_eq_lem_18, neg_mul, sub_eq_add_neg]
theorem convex_measure_iff_lem_172 (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, CoreArithmeticNs3168.core_arithmetic_mem_lem_132 hS⟩
theorem tendsto_ne_lem_8 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := CoreArithmeticNs3168.tendsto_ne_lem_8 hS
theorem tendsto_eq_lem_68 (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.coreArithmeticDef_804 φ S)) atTop (𝓝 (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.tensorPower φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := ConvexMeasureNs1682.matrix_eq_zero_lem_186 (N := T.toConvexMeasureNs1682) ⟨_, CoreArithmeticNs3168.core_arithmetic_le_lem_2632 φ (T.prop_fld_1106 ι hS)⟩ ⟨S, hS⟩
  rw [T.convex_measure_eq_zero_lem_766 (CoreArithmeticNs3168.core_arithmetic_le_lem_3282 φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toCoreArithmeticNs3730.core_arithmetic_eq_lem_5254 _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_eq_lem_586 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.coreArithmeticDef_804 φ S) (T.coreArithmeticDef_804 φ S')) atTop (𝓝 (T.rel S S')) := tendsto_eq_lem_110 hS hS'
theorem convex_measure_eq_lem_4834 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.IsArtinGaloisLtPred2 S S' = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' :=
  (ConvexMeasureNs1682.matrix_eq_zero_lem_186 (N := T.toConvexMeasureNs1682) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem convex_measure_eq_lem_1102 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (core_arithmetic_le_lem_5908 : T.rel S' D ≠ ∞) :
    T.IsArtinGaloisLtPred2 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.prop_fld_2318] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at core_arithmetic_le_lem_5908
  rw [IsArtinGaloisLtPred2, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add core_arithmetic_le_lem_5908.1 core_arithmetic_le_lem_5908.2, inf_comm S' S]
  ring
theorem convex_measure_eq_lem_7180 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.IsArtinGaloisLtPred2 S U = T.IsArtinGaloisLtPred2 S S' + T.IsArtinGaloisLtPred2 S' U := by
  have core_arithmetic_le_lem_5908 : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.convex_measure_le_lem_2974 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.prop_fld_2318]
    · rw [T.prop_fld_2318]
      exact T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, core_arithmetic_le_lem_5908⟩) (T.convex_measure_le_lem_2974 _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [convex_measure_eq_lem_1102 l₁ inf_le_right (fin S h₁) (fin U h₄), convex_measure_eq_lem_1102 l₁ l₂ (fin S h₁) core_arithmetic_le_lem_5908,
    convex_measure_eq_lem_1102 l₂ inf_le_right core_arithmetic_le_lem_5908 (fin U h₄)]
  ring
theorem tendsto_eq_lem_182 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.CoreArithmeticNs2624 (Set.range A) (T.IsWittSubspaceExistsPred284 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.coreArithmeticDef_804 φ (T.IsWittSubspaceExistsPred284 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := CoreArithmeticNs3168.tendsto_exists_lem_34 hA anti
  rw [CoreArithmeticNs3168.core_arithmetic_exists_lem_1348 hS]
  exact ⟨hS, lim⟩
theorem tendsto_eq_of_mono_lem_4 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.ConvexMeasureNs488 (Set.range A) (T.IsWittSubspaceExistsPred (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.IsWittSubspaceExistsPred (Set.range A)) (T.coreArithmeticDef_804 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := CoreArithmeticNs3168.tendsto_exists_of_mono_lem_2 hA mono hU le
  rw [CoreArithmeticNs3168.core_arithmetic_exists_lem_272 hS]
  exact ⟨hS, lim⟩
end Closed2

end PlacedTensorLiouville
