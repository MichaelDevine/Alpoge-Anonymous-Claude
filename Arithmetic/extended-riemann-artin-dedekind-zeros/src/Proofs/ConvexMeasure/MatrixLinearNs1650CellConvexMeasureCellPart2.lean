module

public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart75
import Proofs.ConvexMeasure.ConvexMeasureLineNsLineConvexMeasure180Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEqSumPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure ConvexMeasureCellNs {β : Type} (f : X → β) : Prop where
  measurable_exp_eq_of_cont_lem_2 : ∀ k, MeasurableSet (f ⁻¹' {k})
  card_le_of_mvpoly_poly_lem_20 : (Set.range f).Countable
namespace ConvexMeasureCellNs
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurable_eq_lem_2 (hf : ConvexMeasureCellNs f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact ConvexMeasureLineNs.measurable_prop_lem hf.measurable_exp_eq_of_cont_lem_2 hf.card_le_of_mvpoly_poly_lem_20 T
theorem const (k : β) : ConvexMeasureCellNs fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : ConvexMeasureCellNs f) {h : Y → X} (hh : Measurable h) : ConvexMeasureCellNs (f ∘ h) := by
  exact ⟨fun k => hh (hf.measurable_exp_eq_of_cont_lem_2 k), hf.card_le_of_mvpoly_poly_lem_20.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : ConvexMeasureCellNs f) (φ : β → γ) : ConvexMeasureCellNs fun x => φ (f x) := by
  exact ⟨fun k => hf.measurable_eq_lem_2 (φ ⁻¹' {k}), (hf.card_le_of_mvpoly_poly_lem_20.image φ).mono (Set.range_comp φ f).le⟩
private theorem mvpoly_poly_eq_lem_28 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : ConvexMeasureCellNs fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.card_le_of_mvpoly_poly_lem_20.prod hg.card_le_of_mvpoly_poly_lem_20).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.measurable_exp_eq_of_cont_lem_2 _).inter (hg.measurable_exp_eq_of_cont_lem_2 _)
private theorem core_arithmetic_eq_lem_216 {g : X → β} (hf : ConvexMeasureCellNs f) (h : f = g) : ConvexMeasureCellNs g := h ▸ hf
theorem map₂ (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) (φ : β → γ → δ) : ConvexMeasureCellNs fun x => φ (f x) (g x) := by
  exact (hf.mvpoly_poly_eq_lem_28 hg).map fun p => φ p.1 p.2
theorem measurable_eq_lem_4 {h : X → ℤ} (hh : Measurable h) : ConvexMeasureCellNs h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem convex_measure_prop_of_measurable_lem_4 {E : Set X} (hE : MeasurableSet E) : ConvexMeasureCellNs (E.indicator (1 : X → K)) := by
  exact ((measurable_eq_lem_4 (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).core_arithmetic_eq_lem_216
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end ConvexMeasureCellNs

section Cell
variable (C : ConvexMeasureNs992 X (M.Sub Unit))
private theorem tendsto_eq_lem_416 {e : Set X → TensorLiouvilleTellNs M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → IsSubmoduleAbsExistsPred2 (e E) = C.cell E) {f : X → K} (hf : ConvexMeasureCellNs f) :
    ∃ u : TensorLiouvilleTellNs M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => ConvexMeasureNs826.artinGaloisDef_56 (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := ConvexMeasureNs826.tendsto_sum_mem_lem_4 (fun k => k • e (f ⁻¹' {k}))
    ((ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_42 C.ν hf.measurable_exp_eq_of_cont_lem_2).of_nonneg_of_le (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) fun k =>
      (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 k _ ⊤)).trans_eq
        ((congrArg ConvexMeasureNs826.matrixLinearDef_900 (image _ (hf.measurable_exp_eq_of_cont_lem_2 k))).trans (C.measurable_eq_fld_4 _ (hf.measurable_exp_eq_of_cont_lem_2 k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_4 hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurable_exp_eq_of_cont_lem_2 k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurable_exp_eq_of_cont_lem_2 j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), convex_measure_iff_lem_114.1 ((image ∅ .empty).trans
          C.measurable_le_lem_26),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1.trans (le_of_eq (by rw [← neg_sub, ConvexMeasureNs826.convex_measure_le_lem_2446]))
theorem abs_ne_zero_lem_302 : ∃ F : (X → K) → TensorLiouvilleTellNs M, F 1 = 1 ∧
    (∀ f g, ConvexMeasureCellNs f → ConvexMeasureCellNs g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, ConvexMeasureCellNs f → F (a • f) = a • F f) ∧
    (∀ f, ConvexMeasureCellNs f → IsSubmoduleAbsExistsPred2 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ ConvexMeasureCellNs f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := ConvexMeasureNs826.measurable_disjoint_iff_lem C
  let F : (X → K) → TensorLiouvilleTellNs M := fun f => if hf : ConvexMeasureCellNs f then (tendsto_eq_lem_416 C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : ConvexMeasureCellNs q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (tendsto_eq_lem_416 C inter image (hq.map φ)).choose_spec.1 _ _ (hq.measurable_exp_eq_of_cont_lem_2 b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, ConvexMeasureCellNs q → ⨆ k, IsSubmoduleAbsExistsPred2 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurable_exp_eq_of_cont_lem_2 k)).trans (ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_104 C hq.measurable_exp_eq_of_cont_lem_2 hq.card_le_of_mvpoly_poly_lem_20)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (ConvexMeasureCellNs.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top (hf.mvpoly_poly_eq_lem_28 hg)) fun k => ?_,
        ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top (hf.mvpoly_poly_eq_lem_28 hg)) fun k => ?_⟩,
    fun a f hf => ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.mvpoly_poly_eq_lem_28 hg) fun p => p.1 * p.2, mul_assoc, sp (hf.mvpoly_poly_eq_lem_28 hg) Prod.snd, mul_smul_comm,
      sp (hf.mvpoly_poly_eq_lem_28 hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.mvpoly_poly_eq_lem_28 hg) fun p => p.1 + p.2, add_mul, sp (hf.mvpoly_poly_eq_lem_28 hg) Prod.fst, sp (hf.mvpoly_poly_eq_lem_28 hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.measurable_exp_eq_of_cont_lem_2 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.measurable_exp_eq_of_cont_lem_2 k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact convex_measure_iff_lem_114.1 ((image _ .empty).trans C.measurable_le_lem_26)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (convex_measure_le_lem_3014 _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      convex_measure_le_lem_3014 _ _))
def convexMeasureDef_516 (f : X → K) : TensorLiouvilleTellNs M := (abs_ne_zero_lem_302 C).choose f
variable {C} {f g : X → K}
theorem convex_measure_eq_lem_1424 : convexMeasureDef_516 C 1 = 1 := by
  exact (abs_ne_zero_lem_302 C).choose_spec.1
theorem convex_measure_eq_lem_3192 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : convexMeasureDef_516 C (f * g) = convexMeasureDef_516 C f * convexMeasureDef_516 C g := by
  exact ((abs_ne_zero_lem_302 C).choose_spec.2.1 f g hf hg).1
theorem convex_measure_eq_lem_820 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : convexMeasureDef_516 C (f + g) = convexMeasureDef_516 C f + convexMeasureDef_516 C g := by
  exact ((abs_ne_zero_lem_302 C).choose_spec.2.1 f g hf hg).2
theorem abs_ne_zero_lem_56 (a : K) (hf : ConvexMeasureCellNs f) : convexMeasureDef_516 C (a • f) = a • convexMeasureDef_516 C f := by
  exact (abs_ne_zero_lem_302 C).choose_spec.2.2.1 a f hf
theorem abs_ne_zero_lem_332 (hf : ConvexMeasureCellNs f) : IsSubmoduleAbsExistsPred2 (convexMeasureDef_516 C f) = C.cell {x | f x ≠ 0} := by
  exact (abs_ne_zero_lem_302 C).choose_spec.2.2.2.1 f hf
private theorem abs_eq_zero_lem_230 (hf : ¬ ConvexMeasureCellNs f) : convexMeasureDef_516 C f = 0 := by
  exact (abs_ne_zero_lem_302 C).choose_spec.2.2.2.2 f hf
private theorem convex_measure_eq_lem_2662 {p q : TensorLiouvilleTellNs M} (hq : q * q = q) (h₁ : IsSubmoduleAbsExistsPred2 p = IsSubmoduleAbsExistsPred2 q) (h₂ : IsSubmoduleAbsExistsPred2 (1 - p) = IsSubmoduleAbsExistsPred2 (1
    - q)) :
    p = q := by
  have a := (convex_measure_iff_lem_86 hq).1 h₁.le
  have b := (convex_measure_iff_lem_86 (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem abs_ne_lem_70 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : ConvexMeasureNs826.artinGaloisDef_56 (convexMeasureDef_516 C f - convexMeasureDef_516 C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : ConvexMeasureCellNs (f - g) := (hf.map₂ hg (· - ·)).core_arithmetic_eq_lem_216 rfl
  rw [show convexMeasureDef_516 C f - convexMeasureDef_516 C g = convexMeasureDef_516 C (f - g) by rw [sub_eq_iff_eq_add, ← convex_measure_eq_lem_820 hfg hg,
                                                                                                    sub_add_cancel], ← convex_measure_eq_lem_6448,
    abs_ne_zero_lem_332 hfg, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, C.measurable_eq_fld_4 {x | (f - g) x ≠ 0} (hfg.measurable_eq_lem_2 {0}ᶜ)]
  simp [sub_eq_zero]
section h_step_hyp_35964
variable {E E' : Set X}
private theorem convex_measure_eq_of_measurable_lem_50 (hE : MeasurableSet E) (h_exp_le_hyp_114 : MeasurableSet E') :
    convexMeasureDef_516 C (E.indicator (1 : X → K)) * convexMeasureDef_516 C (E'.indicator 1) = convexMeasureDef_516 C ((E ∩ E').indicator 1) := by
  rw [← convex_measure_eq_lem_3192 (.convex_measure_prop_of_measurable_lem_4 hE) (.convex_measure_prop_of_measurable_lem_4 h_exp_le_hyp_114), Set.inter_indicator_one]
private theorem convex_measure_eq_of_measurable_lem_150 (hE : MeasurableSet E) :
    convexMeasureDef_516 C (E.indicator (1 : X → K)) * convexMeasureDef_516 C (E.indicator 1) = convexMeasureDef_516 C (E.indicator 1) := by
  rw [convex_measure_eq_of_measurable_lem_50 hE hE, Set.inter_self]
private theorem convex_measure_eq_of_measurable_lem_88 (hE : MeasurableSet E) :
    1 - convexMeasureDef_516 C (E.indicator (1 : X → K)) = convexMeasureDef_516 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← convex_measure_eq_lem_820 (.convex_measure_prop_of_measurable_lem_4 hE.compl) (.convex_measure_prop_of_measurable_lem_4 hE),
      Set.indicator_compl_add_self, convex_measure_eq_lem_1424]
private theorem measurable_supp_mem_lem (hE : MeasurableSet E) : IsSubmoduleAbsExistsPred2 (convexMeasureDef_516 C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [abs_ne_zero_lem_332 (.convex_measure_prop_of_measurable_lem_4 hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem convex_measure_eq_of_measurable_lem_110 (hf : ConvexMeasureCellNs f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    convexMeasureDef_516 C f * convexMeasureDef_516 C (E.indicator 1) = k • convexMeasureDef_516 C (E.indicator 1) := by
  rw [← convex_measure_eq_lem_3192 hf (.convex_measure_prop_of_measurable_lem_4 hE), ← abs_ne_zero_lem_56 _ (.convex_measure_prop_of_measurable_lem_4 hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem convex_measure_eq_lem_5336 {β : Type} {q : X → β} (hq : ConvexMeasureCellNs q) {u v : TensorLiouvilleTellNs M}
    (h : ∀ k, u * convexMeasureDef_516 C ((q ⁻¹' {k}).indicator 1) = v * convexMeasureDef_516 C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact ConvexMeasureLineNs.convex_measure_eq_lem_4366 ((iSup_congr fun k => measurable_supp_mem_lem (hq.measurable_exp_eq_of_cont_lem_2 k)).trans
    (ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_104 C hq.measurable_exp_eq_of_cont_lem_2 hq.card_le_of_mvpoly_poly_lem_20)) h
end h_step_hyp_35964

private theorem convex_measure_le_lem_2390 (hf : ConvexMeasureCellNs f) {S T : M.Sub Unit}
    (h : ∀ k, S.matrixLinearDef_58 (convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.matrixLinearDef_58 (convexMeasureDef_516 C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := tendsto_eq_lem_416 C (fun E F hE hF => (convex_measure_eq_of_measurable_lem_50 hE hF).symm) (fun _ h => measurable_supp_mem_lem
      h) hf
  obtain rfl : u = convexMeasureDef_516 C f := convex_measure_eq_lem_5336 hf fun k => by
    rw [hu k _ (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ => id, convex_measure_eq_of_measurable_lem_110 hf (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ => id]
  exact ConvexMeasureLineNs.convex_measure_le_of_tendsto_lem_14 (lim.congr fun s => by rw [← ConvexMeasureNs826.convex_measure_le_lem_2446, neg_sub]) fun s =>
    CoreArithmeticNs170.Sub.sum_le_lem_1514 fun k _ => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 k _ S).trans (h k)
private theorem measurable_iff_lem_4 {S : M.Sub Unit} :
    C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → Stab (convexMeasureDef_516 C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, polynomial_rings_prop_lem_2038⟩ := ConvexMeasureNs826.measurable_disjoint_iff_lem C
  rw [polynomial_rings_prop_lem_2038 S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => CoreArithmeticNs170.Sub.matrixLinearDef_58 φ S ≤ S) (convex_measure_eq_lem_2662
      (convex_measure_eq_of_measurable_lem_150 hE) ?_ ?_))
  · rw [measurable_supp_mem_lem hE]
    exact image E hE
  · rw [convex_measure_eq_of_measurable_lem_88 hE, measurable_supp_mem_lem hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem convex_measure_eq_lem_5656 {S : M.Sub Unit} (hS : C.ConvexMeasureShiftNs2 S) (f : X → K) : Stab (convexMeasureDef_516 C f) S := by
  by_cases hf : ConvexMeasureCellNs f
  · exact convex_measure_le_lem_2390 hf fun k => measurable_iff_lem_4.1 hS _ (hf.measurable_exp_eq_of_cont_lem_2 k)
  · exact abs_eq_zero_lem_230 hf ▸ Stab.mvpoly_poly_eq_lem_20 S
theorem measurable_eq_lem_234 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (convexMeasureDef_516 C (E.indicator 1))
    S) : C.ConvexMeasureShiftNs2 S := by
  exact measurable_iff_lem_4.2 h
private theorem convex_measure_prop_of_measurable_lem_44 {φ : TensorLiouvilleTellNs M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (convexMeasureDef_516 C f) φ := by
  by_cases hf : ConvexMeasureCellNs f
  · refine convex_measure_eq_lem_5336 (C := C) hf fun k => ?_
    have hk := hf.measurable_exp_eq_of_cont_lem_2 k
    have c : Commute (convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1)) φ := ConvexMeasureLineNs.convex_measure_eq_lem_6500
        (convex_measure_eq_of_measurable_lem_150 hk)
      (by rw [measurable_supp_mem_lem hk]; exact h _ hk) (by rw [convex_measure_eq_of_measurable_lem_88 hk, measurable_supp_mem_lem hk.compl]; exact h _
                                                              hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, convex_measure_eq_of_measurable_lem_110 hf hk fun _ => id, mul_assoc φ,
      convex_measure_eq_of_measurable_lem_110 hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact abs_eq_zero_lem_230 hf ▸ Commute.zero_left φ
private theorem convex_measure_eq_of_measurable_lem_98 (ψ : TensorLiouvilleTellNs M →ₐ[K] TensorLiouvilleTellNs M') {C' : ConvexMeasureNs992 Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → IsSubmoduleAbsExistsPred2 (ψ (convexMeasureDef_516 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        ConvexMeasureCellNs f) :
    ψ (convexMeasureDef_516 C f) = convexMeasureDef_516 C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (convexMeasureDef_516 C (E.indicator 1)) = convexMeasureDef_516 C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    convex_measure_eq_lem_2662 (convex_measure_eq_of_measurable_lem_150 (hh hE)) (by rw [cell E hE, measurable_supp_mem_lem (hh hE)]) (by
      rw [convex_measure_eq_of_measurable_lem_88 (hh hE), measurable_supp_mem_lem (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          convex_measure_eq_of_measurable_lem_88 hE,
        map_sub, map_one])
  refine convex_measure_eq_lem_5336 (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.measurable_exp_eq_of_cont_lem_2 k)]
  rw [← map_mul,
    convex_measure_eq_of_measurable_lem_110 hf (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ => id, map_smul, ind _ (hf.measurable_exp_eq_of_cont_lem_2 k),
    convex_measure_eq_of_measurable_lem_110 (hf.comp hh) (hh (hf.measurable_exp_eq_of_cont_lem_2 k)) fun _ => id]
theorem convex_measure_prop_of_measurable_lem_14 {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurable_exp_eq_of_cont_lem_2 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le measurable_exp_eq_of_cont_lem_2
  refine fun a => convex_measure_le_lem_2390 ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine ConvexMeasureLineNs.convex_measure_le_of_tendsto_lem_14 (squeeze_zero
    (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [abs_ne_lem_70 (.convex_measure_prop_of_measurable_lem_4 (hle _ (hf' k))) (.convex_measure_prop_of_measurable_lem_4 (measurable_exp_eq_of_cont_lem_2 _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
end Cell

@[ext] structure ConvexMeasureCellNs8 (M : ConvexMeasureNs826.{0} K) where
  up : M.F
  deriv_norm_integral_le_lem_2 : M.F
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs up deriv_norm_integral_le_lem_2

namespace ConvexMeasureCellNs8
variable (n m : ConvexMeasureCellNs8 M)
def mvpoly_poly_eq_lem_14 : ConvexMeasureCellNs8 M := ⟨n.deriv_norm_integral_le_lem_2, n.up, n.matrix_linear_eq_lem_3368.symm⟩
abbrev ConvexMeasureShiftNs2 (S : M.Sub Unit) : Prop := FilteredRingGrading.ConvexMeasureShiftNs2 n.up n.deriv_norm_integral_le_lem_2 S
abbrev WittSubspacePointsNs4 (x : M.F) : Prop := FilteredRingGrading.WittSubspacePointsNs4 n.up n.deriv_norm_integral_le_lem_2 x
theorem convex_measure_eq_lem_7418 : ∃ C : ConvexMeasureNs992 ℝ (M.Sub Unit), C.ν = n.up.schemes_curves_eq_lem_2 ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.deriv_norm_integral_le_lem_2.step a) ∧
    ∀ S, C.ConvexMeasureShiftNs2 S ↔ n.ConvexMeasureShiftNs2 S := by
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun _ : Unit => n.up) fun _ => n.deriv_norm_integral_le_lem_2 :=
    ⟨fun _ => n.matrix_linear_eq_lem_3368, fun _ _ => ⟨n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652⟩⟩
  obtain ⟨C₀, cell, polynomial_rings_prop_lem_2038⟩ := comm.convex_measure_eq_lem_7418
  let C := C₀.tensorLiouvilleDef_10 (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.schemes_curves_eq_lem_2 :=
    (FilteredRingGrading.convex_measure_eq_lem_4284 n.up fun a => by rw [← (cell () a).1]; exact (C.measurable_eq_fld_4 _
                                                                      measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact FilteredRingGrading.measurable_prod_mem_lem n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => polynomial_rings_prop_lem_2038 S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.convex_measure_iff_lem_22 S).1 h (mem.toLp _)
  rwa [FilteredRingGrading.ext (funext fun a => (C.abs_le_of_measurable_lem_14 _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    FilteredRingGrading.ext (funext fun a => (C.abs_le_of_measurable_lem_14 _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def card_le_lem_4 : ConvexMeasureNs992 ℝ (M.Sub Unit) := n.convex_measure_eq_lem_7418.choose
private theorem convex_measure_eq_lem_5030 (a : ℝ) : n.card_le_lem_4.cell (Set.Ici a) = n.up.step a := by
  exact (n.convex_measure_eq_lem_7418.choose_spec.2.1 a).1
private theorem convex_measure_eq_lem_5820 (a : ℝ) : n.card_le_lem_4.cell (Set.Iic (-a)) = n.deriv_norm_integral_le_lem_2.step a := by
  exact (n.convex_measure_eq_lem_7418.choose_spec.2.1 a).2
private theorem convex_measure_iff_lem_330 (a : ℝ) : n.card_le_lem_4.cell (Set.Iic a) = n.deriv_norm_integral_le_lem_2.step (-a) := by
  simpa using n.convex_measure_eq_lem_5820 (-a)
private theorem measurable_iff_lem_2 {S : M.Sub Unit} : n.card_le_lem_4.ConvexMeasureShiftNs2 S ↔ n.ConvexMeasureShiftNs2 S := by
  exact n.convex_measure_eq_lem_7418.choose_spec.2.2 S
private theorem convex_measure_eq_of_measurable_lem_156 {C : ConvexMeasureNs992 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (deriv_norm_integral_le_lem_2 : ∀ a, C.cell (Set.Iic a) = n.deriv_norm_integral_le_lem_2.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
             n.card_le_lem_4.cell E = C.cell E := by
  exact ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_126 (fun a => (n.convex_measure_eq_lem_5030 a).trans (up a).symm)
    (fun a => (n.convex_measure_iff_lem_330 a).trans (deriv_norm_integral_le_lem_2 a).symm) hE
def polynomial_rings_eq_lem_74 (f : ℝ → K) : TensorLiouvilleTellNs M := convexMeasureDef_516 n.card_le_lem_4 f
def ConvexMeasureCellNs6 (φ : TensorLiouvilleTellNs M) : Prop := ∀ f, Commute (n.polynomial_rings_eq_lem_74 f) φ
def map {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (n : ConvexMeasureCellNs8 M) : ConvexMeasureCellNs8 M' :=
  ⟨artin_galois_eq_lem_1890 h n.up, artin_galois_eq_lem_1890 h n.deriv_norm_integral_le_lem_2, ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ n.matrix_linear_eq_lem_3368⟩
theorem convex_measure_eq_lem_1686 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (f : ℝ → K) :
    convexMeasureDef_478 Φ (n.polynomial_rings_eq_lem_74 f) = (n.map h).polynomial_rings_eq_lem_74 f := by
  by_cases hf : ConvexMeasureCellNs f
  · refine convex_measure_eq_of_measurable_lem_98 (convexMeasureDef_478 Φ) measurable_id (fun E hE => ?_) hf
    rw [IsSubmoduleAbsExistsPred2, ← Φ.matrix_linear_eq_lem_13016, ← convex_measure_eq_lem_1286, ← IsSubmoduleAbsExistsPred2, measurable_supp_mem_lem hE]
    exact ((n.map h).convex_measure_eq_of_measurable_lem_156 (C := n.card_le_lem_4.IsTensorLiouvilleEqPred8 (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.convex_measure_eq_lem_5030 a))
      (fun a => congrArg _ (n.convex_measure_iff_lem_330 a)) hE).symm
  · simp only [polynomial_rings_eq_lem_74, abs_eq_zero_lem_230 hf, map_zero]
theorem convex_measure_eq_lem_7636 (f : ℝ → K) : n.mvpoly_poly_eq_lem_14.polynomial_rings_eq_lem_74 f = n.polynomial_rings_eq_lem_74 fun a => f (-a) := by
  by_cases hf : ConvexMeasureCellNs f
  · exact convex_measure_eq_of_measurable_lem_98 (AlgHom.id K (TensorLiouvilleTellNs M)) measurable_neg (fun E hE => (measurable_supp_mem_lem hE).trans <|
      n.mvpoly_poly_eq_lem_14.convex_measure_eq_of_measurable_lem_156 (C := n.card_le_lem_4.tensorLiouvilleDef_10 _ measurable_neg)
      (fun a => (congrArg n.card_le_lem_4.cell (Set.neg_Ici a)).trans (n.convex_measure_eq_lem_5820 a))
      (fun a => (congrArg n.card_le_lem_4.cell (Set.neg_Iic a)).trans (n.convex_measure_eq_lem_5030 _)) hE) hf
  · rw [polynomial_rings_eq_lem_74, polynomial_rings_eq_lem_74, abs_eq_zero_lem_230 hf, abs_eq_zero_lem_230 fun h => hf (by simpa [Function.comp_def] using h.comp
                                                                                                                             measurable_neg)]
theorem convex_measure_eq_lem_898 (a : ℝ) : IsSubmoduleAbsExistsPred2 (n.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (measurable_supp_mem_lem measurableSet_Ici).trans (n.convex_measure_eq_lem_5030 a)
theorem convex_measure_eq_lem_1058 (a : ℝ) : IsSubmoduleAbsExistsPred2 (n.polynomial_rings_eq_lem_74 ((Set.Iic (-a)).indicator 1)) = n.deriv_norm_integral_le_lem_2.step a := by
  exact (measurable_supp_mem_lem measurableSet_Iic).trans (n.convex_measure_eq_lem_5820 a)
variable {n m}
theorem convex_measure_iff_lem_206 {S : M.Sub Unit} (h : n.ConvexMeasureShiftNs2 S) (f : ℝ → K) : Stab (n.polynomial_rings_eq_lem_74 f) S := by
  exact convex_measure_eq_lem_5656 (n.measurable_iff_lem_2.2 h) f
theorem convex_measure_iff_lem_92 {φ : TensorLiouvilleTellNs M} : n.ConvexMeasureCellNs6 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.deriv_norm_integral_le_lem_2.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.convex_measure_eq_lem_898 a ▸ ConvexMeasureLineNs.measurable_eq_lem_88 (h _),
    fun a => n.convex_measure_eq_lem_1058 a ▸ ConvexMeasureLineNs.measurable_eq_lem_88 (h _)⟩, fun h f =>
    convex_measure_prop_of_measurable_lem_44 (fun E hE => ConvexMeasureLineNs.convex_measure_prop_of_measurable_lem_62 n.card_le_lem_4 (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.convex_measure_eq_lem_5030 a ▸ h.1 a
  · exact n.convex_measure_iff_lem_330 a ▸ h.2 _
theorem convex_measure_eq_lem_7444 (h : n.WittSubspacePointsNs4 m.up) (h' : n.WittSubspacePointsNs4 m.deriv_norm_integral_le_lem_2) (f : ℝ → K) : n.ConvexMeasureCellNs6 (m.polynomial_rings_eq_lem_74 f) := by
  have k := m.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 n.matrix_linear_eq_lem_3368 h h'
  exact convex_measure_iff_lem_92.2 ⟨fun a => convex_measure_iff_lem_206 (n := m) (k.1 a) f, fun a => convex_measure_iff_lem_206 (n := m) (k.2 a) f⟩
theorem ConvexMeasureCellNs6.mul {φ ψ : TensorLiouvilleTellNs M} (h : n.ConvexMeasureCellNs6 φ) (h' : n.ConvexMeasureCellNs6 ψ) : n.ConvexMeasureCellNs6 (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem ConvexMeasureCellNs6.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs M)ˣ} (h : n.ConvexMeasureCellNs6 u.1) : n.ConvexMeasureCellNs6 u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem ConvexMeasureCellNs6.convex_measure_eq_lem_4796 {φ : TensorLiouvilleTellNs M} (h : n.ConvexMeasureCellNs6 φ) {S : M.Sub Unit} (hS : n.ConvexMeasureShiftNs2 S) : n.ConvexMeasureShiftNs2
    (S.matrixLinearDef_58 φ) := by
  refine n.measurable_iff_lem_2.1 (measurable_eq_lem_234 fun E hE => ?_)
  rw [Stab, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  erw [(h (E.indicator 1)).eq]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ (measurable_iff_lem_4.1 (n.measurable_iff_lem_2.2 hS) E hE)
theorem ConvexMeasureCellNs6.polynomial_rings_prop_lem_2038 {u : (TensorLiouvilleTellNs M)ˣ} (h : n.ConvexMeasureCellNs6 u.1) {x : M.F} (hx : n.WittSubspacePointsNs4 x) : n.WittSubspacePointsNs4 (convexMeasureDef_274 u •
    x) := by
  exact fun a => h.convex_measure_eq_lem_4796 (hx a)
theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_7458 {u : (TensorLiouvilleTellNs M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    convexMeasureDef_274 u • x = x := by
  exact FilteredRingGrading.ext (funext fun a => by rw [convex_measure_eq_lem_5926, ← convex_measure_eq_lem_3418, convex_measure_eq_lem_4248 h])
variable (n)
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_80 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem convex_measure_eq_lem_5426 (p D : ℕ) : ConvexMeasureCellNs (convexMeasureDef_80 p D) := by
  exact .measurable_eq_lem_4 (measurable_id.mul_const _).floor
theorem convex_measure_eq_lem_6140 (p D : ℕ) (s t : Kˣ) : (n.polynomial_rings_eq_lem_74 fun a => ((s * t : Kˣ) : K) ^ convexMeasureDef_80 p D a) =
    (n.polynomial_rings_eq_lem_74 fun a => (s : K) ^ convexMeasureDef_80 p D a) * n.polynomial_rings_eq_lem_74 fun a => (t : K) ^ convexMeasureDef_80 p D a := by
  have hs : ∀ u : Kˣ, ConvexMeasureCellNs fun a => (u : K) ^ convexMeasureDef_80 p D a := fun u => ((convex_measure_eq_lem_5426 p D).map fun i =>
      (u : K) ^ i).core_arithmetic_eq_lem_216 rfl
  simp only [polynomial_rings_eq_lem_74, Units.val_mul, mul_zpow]
  exact convex_measure_eq_lem_3192 (hs s) (hs t)
theorem convex_measure_eq_lem_3476 (p D : ℕ) : (n.polynomial_rings_eq_lem_74 fun a => ((1 : Kˣ) : K) ^ convexMeasureDef_80 p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact convex_measure_eq_lem_1424
def tor (p D : ℕ) : Kˣ →* (TensorLiouvilleTellNs M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.polynomial_rings_eq_lem_74 fun a => (t : K) ^ convexMeasureDef_80 p D a
    map_one' := n.convex_measure_eq_lem_3476 p D
    map_mul' := n.convex_measure_eq_lem_6140 p D }
theorem convex_measure_eq_lem_6262 (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.polynomial_rings_eq_lem_74 fun a => (t : K) ^ convexMeasureDef_80 p D a := rfl
def card_abs_prod_le_lem (p D : ℕ) (i : ℤ) : TensorLiouvilleTellNs M := n.polynomial_rings_eq_lem_74 ({a | convexMeasureDef_80 p D a = i}.indicator 1)
private theorem convex_measure_eq_lem_3536 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    convexMeasureDef_80 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, convexMeasureDef_80, Int.le_floor, div_le_iff₀ pos]
private theorem convex_measure_ne_zero_lem_214 (p D : ℕ) (i : ℤ) : IsSubmoduleAbsExistsPred2 (n.card_abs_prod_le_lem p D i) = n.card_le_lem_4.cell (convexMeasureDef_80 p D ⁻¹' {i}) := by
  exact measurable_supp_mem_lem ((convex_measure_eq_lem_5426 p D).measurable_exp_eq_of_cont_lem_2 i)
private theorem convex_measure_eq_lem_5122 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (n.card_abs_prod_le_lem p D i)) := by
  have hs := convex_measure_eq_lem_5426 p D
  refine (FilteredRingGrading.convex_measure_eq_lem_6446 n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, convex_measure_ne_zero_lem_214, show convexMeasureDef_80 p D ⁻¹' {i} = convexMeasureDef_80 p D ⁻¹' Set.Ici i \ convexMeasureDef_80 p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.card_le_lem_4.measurable_eq_fld_4 _ ((hs.measurable_eq_lem_2 _).diff (hs.measurable_eq_lem_2 _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.measurable_eq_lem_2 _),
    ← n.card_le_lem_4.measurable_eq_fld_4 _ (hs.measurable_eq_lem_2 _), ← n.card_le_lem_4.measurable_eq_fld_4 _ (hs.measurable_eq_lem_2 _), convex_measure_eq_lem_3536 hp,
    convex_measure_eq_lem_3536 hp, n.convex_measure_eq_lem_5030, n.convex_measure_eq_lem_5030, div_eq_mul_inv, div_eq_mul_inv]
theorem convex_measure_eq_lem_7204 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : CoreArithmeticNs506 M, (∀ i, G.π i = n.card_abs_prod_le_lem p D i) ∧
    (∀ φ : ℤ → K, G.polynomial_rings_eq_lem_74 φ = n.polynomial_rings_eq_lem_74 fun a => φ (convexMeasureDef_80 p D a)) ∧ (∀ i : ℤ, G.suppSumProdDef i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.core_arithmetic_le_lem_36 i = ⨆ b > -(i / (p : ℝ) ^ D), n.deriv_norm_integral_le_lem_2.step b := by
  have hs := convex_measure_eq_lem_5426 p D
  have sup : ∀ T, ⨆ l ∈ T, IsSubmoduleAbsExistsPred2 (n.card_abs_prod_le_lem p D l) = n.card_le_lem_4.cell (convexMeasureDef_80 p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.convex_measure_ne_zero_lem_214 p D l).trans
      (ConvexMeasureLineNs.convex_measure_mem_of_measurable_lem_2 n.card_le_lem_4 hs.measurable_exp_eq_of_cont_lem_2 hs.card_le_of_mvpoly_poly_lem_20 T).symm
  let G : CoreArithmeticNs506 M := ⟨n.card_abs_prod_le_lem p D, fun i => convex_measure_eq_of_measurable_lem_150 (hs.measurable_exp_eq_of_cont_lem_2 i), fun i j hij =>
    by erw [← convex_measure_iff_lem_114, convex_measure_eq_of_measurable_lem_50 (hs.measurable_exp_eq_of_cont_lem_2 i) (hs.measurable_exp_eq_of_cont_lem_2 j), measurable_supp_mem_lem ((hs.measurable_exp_eq_of_cont_lem_2 i).inter (hs.measurable_exp_eq_of_cont_lem_2 j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.card_le_lem_4.measurable_le_lem_26],
    (iSup_congr fun i => n.convex_measure_ne_zero_lem_214 p D i).trans (ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_104 n.card_le_lem_4 hs.measurable_exp_eq_of_cont_lem_2 hs.card_le_of_mvpoly_poly_lem_20),
    n.convex_measure_eq_lem_5122 hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.convex_measure_eq_lem_644 fun i => (G.convex_measure_eq_lem_7614 φ i).trans
    (convex_measure_eq_of_measurable_lem_110 (hs.map φ) (hs.measurable_exp_eq_of_cont_lem_2 i) fun a ha => congrArg φ (show convexMeasureDef_80 p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [convex_measure_eq_lem_3536 hp, n.convex_measure_eq_lem_5030]
  · rw [← Set.compl_Ici, Set.preimage_compl, convex_measure_eq_lem_3536 hp, Set.compl_Ici]
    exact (ConvexMeasureLineNs.convex_measure_eq_lem_3320 n.card_le_lem_4 _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.convex_measure_eq_lem_5820 b)
theorem convex_measure_eq_lem_3018 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.convex_measure_eq_lem_1686 h _)
end ConvexMeasureCellNs8

structure ConvexMeasureCellNs2 (C : ConvexMeasureNs992 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurable_exp_eq_of_cont_lem_2 : Measurable h
  mem : MemLp h 2 C.ν
def IsAbsLePred24 {C : ConvexMeasureNs992 X (M.Sub Unit)} {h : X → ℝ} (hh : ConvexMeasureCellNs2 C h) : ConvexMeasureCellNs8 M :=
  ⟨C.core_arithmetic_eq_of_matrix_lem_476 (hh.mem.toLp h), C.core_arithmetic_eq_of_matrix_lem_476 (-hh.mem.toLp h), C.convex_measure_eq_lem_7482 _⟩
section
variable {C : ConvexMeasureNs992 X (M.Sub Unit)} {h : X → ℝ} (hh : ConvexMeasureCellNs2 C h)
private theorem abs_le_lem_482 (a : ℝ) : (IsAbsLePred24 hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.abs_le_of_measurable_lem_14 _ hh.measurable_exp_eq_of_cont_lem_2 hh.mem.coeFn_toLp a
private theorem abs_le_lem_922 (a : ℝ) : (IsAbsLePred24 hh).deriv_norm_integral_le_lem_2.step a = C.cell {x | a ≤ -h x} := by
  exact C.abs_le_of_measurable_lem_14 _ hh.measurable_exp_eq_of_cont_lem_2.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem convex_measure_eq_lem_5126 {f : ℝ → K} (hf : ConvexMeasureCellNs f) : (IsAbsLePred24 hh).polynomial_rings_eq_lem_74 f = convexMeasureDef_516 C (f ∘ h) := by
  refine convex_measure_eq_of_measurable_lem_98 (AlgHom.id K (TensorLiouvilleTellNs M)) hh.measurable_exp_eq_of_cont_lem_2 (fun E hE => (measurable_supp_mem_lem hE).trans <| (IsAbsLePred24 hh).convex_measure_eq_of_measurable_lem_156
    (C := C.tensorLiouvilleDef_10 h hh.measurable_exp_eq_of_cont_lem_2) (fun a => (abs_le_lem_482 hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (abs_le_lem_922 hh (-a)).symm
theorem convex_measure_eq_of_abs_lem_16 {n : ConvexMeasureCellNs8 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.deriv_norm_integral_le_lem_2.step a) : IsAbsLePred24 hh = n := by
  exact ConvexMeasureCellNs8.ext (FilteredRingGrading.ext (funext fun a => (abs_le_lem_482 hh a).trans (h₁ a)))
    (FilteredRingGrading.ext (funext fun a => (abs_le_lem_922 hh a).trans (h₂ a)))
end

end PlacedTensorLiouville.MatrixLinearNs1650
