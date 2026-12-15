module

public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansion
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart31
import Proofs.ConvexMeasure.ConvexMeasureLineNsLineConvexMeasure180
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEqSum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure ConvexMeasureCellNs {β : Type} (f : X → β) : Prop where
  measurable_exp_eq_of_cont_lem_2 : ∀ k, MeasurableSet (f ⁻¹' {k})
  card_le_of_mvpoly_poly_lem_20 : (Set.range f).Countable
namespace ConvexMeasureCellNs
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurable_eq_lem_2 (hf : ConvexMeasureCellNs f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  ConvexMeasureLineNs.measurable_prop_lem hf.measurable_exp_eq_of_cont_lem_2 hf.card_le_of_mvpoly_poly_lem_20 T
theorem const (k : β) : ConvexMeasureCellNs fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : ConvexMeasureCellNs f) {h : Y → X} (hh : Measurable h) : ConvexMeasureCellNs (f ∘ h) :=
  ⟨fun k => hh (hf.measurable_exp_eq_of_cont_lem_2 k), hf.card_le_of_mvpoly_poly_lem_20.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : ConvexMeasureCellNs f) (φ : β → γ) : ConvexMeasureCellNs fun x => φ (f x) :=
  ⟨fun k => hf.measurable_eq_lem_2 (φ ⁻¹' {k}), (hf.card_le_of_mvpoly_poly_lem_20.image φ).mono (Set.range_comp φ f).le⟩
private theorem mvpoly_poly_eq_lem_28 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : ConvexMeasureCellNs fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.measurable_exp_eq_of_cont_lem_2 k.1).inter (hg.measurable_exp_eq_of_cont_lem_2 k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.card_le_of_mvpoly_poly_lem_20.prod hg.card_le_of_mvpoly_poly_lem_20).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) (φ : β → γ → δ) : ConvexMeasureCellNs fun x => φ (f x) (g x) :=
  (hf.mvpoly_poly_eq_lem_28 hg).map fun k => φ k.1 k.2
theorem measurable_eq_lem_4 {h : X → ℤ} (hh : Measurable h) : ConvexMeasureCellNs h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem convex_measure_prop_of_measurable_lem_4 {E : Set X} (hE : MeasurableSet E) : ConvexMeasureCellNs (E.indicator (1 : X → K)) := by
  classical
  have prop : ConvexMeasureCellNs fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end ConvexMeasureCellNs

section Cell
variable (C : ConvexMeasureNs992 X (M.Sub Unit))
private theorem sum_eq_zero_lem_4 {e : Set X → TensorLiouvilleTellNs M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → IsSubmoduleAbsExistsPred2 (e E) = C.cell E) {f : X → K} (hf : ConvexMeasureCellNs f) :
    ∃ u : TensorLiouvilleTellNs M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := ConvexMeasureNs826.tendsto_sum_mem_lem_4 (fun k => k • e (f ⁻¹' {k}))
    ((ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_42 C.ν hf.measurable_exp_eq_of_cont_lem_2).of_nonneg_of_le (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) fun k =>
      (ConvexMeasureNs826.core_arithmetic_le_lem_1328 ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 k _ ⊤).trans (image _ (hf.measurable_exp_eq_of_cont_lem_2 k)).le)).trans
        (C.measurable_eq_fld_4 _ (hf.measurable_exp_eq_of_cont_lem_2 k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_4 hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := convex_measure_iff_lem_114.1 ((image _ .empty).trans C.measurable_le_lem_26)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurable_exp_eq_of_cont_lem_2 k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurable_exp_eq_of_cont_lem_2 j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1
theorem abs_ne_zero_lem_302 : ∃ F : (X → K) → TensorLiouvilleTellNs M, F 1 = 1 ∧
    (∀ f g, ConvexMeasureCellNs f → ConvexMeasureCellNs g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, ConvexMeasureCellNs f → F (a • f) = a • F f) ∧
    (∀ f, ConvexMeasureCellNs f → IsSubmoduleAbsExistsPred2 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ ConvexMeasureCellNs f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := ConvexMeasureNs826.measurable_disjoint_iff_lem C
  choose u hu using fun f (hf : ConvexMeasureCellNs f) => sum_eq_zero_lem_4 C inter image hf
  let F : (X → K) → TensorLiouvilleTellNs M := fun f => if hf : ConvexMeasureCellNs f then u f hf else 0
  have spec : ∀ {f}, ConvexMeasureCellNs f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, ConvexMeasureCellNs q → ⨆ k, IsSubmoduleAbsExistsPred2 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurable_exp_eq_of_cont_lem_2 k)).trans (ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_104 C hq.measurable_exp_eq_of_cont_lem_2 hq.card_le_of_mvpoly_poly_lem_20)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have measurable_exp_eq_of_cont_lem_2 := (hf.mvpoly_poly_eq_lem_28 hg).measurable_exp_eq_of_cont_lem_2
    have fst := fun k => spec hf k.1 _ (measurable_exp_eq_of_cont_lem_2 k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (measurable_exp_eq_of_cont_lem_2 k) fun _ hx => congrArg Prod.snd hx
    refine ⟨ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top (hf.mvpoly_poly_eq_lem_28 hg)) fun k => ?_, ConvexMeasureLineNs.convex_measure_eq_lem_4366 (top (hf.mvpoly_poly_eq_lem_28 hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (measurable_exp_eq_of_cont_lem_2 k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (measurable_exp_eq_of_cont_lem_2 k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ hx => congrArg (a * ·) hx
  · have cells := ConvexMeasureLineNs.convex_measure_mem_of_measurable_lem_2 C hf.measurable_exp_eq_of_cont_lem_2 hf.card_le_of_mvpoly_poly_lem_20 {0}ᶜ
    rw [IsSubmoduleAbsExistsPred2, ← top hf, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← convex_measure_le_lem_2714, spec hf k _ (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, convex_measure_iff_lem_114]
    · rw [ConvexMeasureLineNs.convex_measure_eq_lem_158 hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), IsSubmoduleAbsExistsPred2, image _ (hf.measurable_exp_eq_of_cont_lem_2 k)]
def convexMeasureDef_516 (f : X → K) : TensorLiouvilleTellNs M := (abs_ne_zero_lem_302 C).choose f
variable {C} {f g : X → K}
theorem convex_measure_eq_lem_1424 : convexMeasureDef_516 C 1 = 1 := (abs_ne_zero_lem_302 C).choose_spec.1
theorem convex_measure_eq_lem_3192 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : convexMeasureDef_516 C (f * g) = convexMeasureDef_516 C f * convexMeasureDef_516 C g :=
  ((abs_ne_zero_lem_302 C).choose_spec.2.1 f g hf hg).1
theorem convex_measure_eq_lem_820 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : convexMeasureDef_516 C (f + g) = convexMeasureDef_516 C f + convexMeasureDef_516 C g :=
  ((abs_ne_zero_lem_302 C).choose_spec.2.1 f g hf hg).2
theorem abs_ne_zero_lem_56 (a : K) (hf : ConvexMeasureCellNs f) : convexMeasureDef_516 C (a • f) = a • convexMeasureDef_516 C f := (abs_ne_zero_lem_302 C).choose_spec.2.2.1 a f hf
theorem abs_ne_zero_lem_332 (hf : ConvexMeasureCellNs f) : IsSubmoduleAbsExistsPred2 (convexMeasureDef_516 C f) = C.cell {x | f x ≠ 0} := (abs_ne_zero_lem_302 C).choose_spec.2.2.2.1 f hf
private theorem abs_eq_zero_lem_230 (hf : ¬ ConvexMeasureCellNs f) : convexMeasureDef_516 C f = 0 := (abs_ne_zero_lem_302 C).choose_spec.2.2.2.2 f hf
theorem abs_ne_lem_70 (hf : ConvexMeasureCellNs f) (hg : ConvexMeasureCellNs g) : ConvexMeasureNs826.artinGaloisDef_56 (convexMeasureDef_516 C f - convexMeasureDef_516 C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : ConvexMeasureCellNs (f - g) := hf.map₂ hg (· - ·)
  have sub : convexMeasureDef_516 C f - convexMeasureDef_516 C g = convexMeasureDef_516 C (f - g) := by rw [sub_eq_iff_eq_add, ← convex_measure_eq_lem_820 simp hg, sub_add_cancel]
  rw [sub, ← convex_measure_eq_lem_6448, abs_ne_zero_lem_332 simp, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, C.measurable_eq_fld_4 {x | (f - g) x ≠ 0} (simp.measurable_eq_lem_2 {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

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
  rw [sub_eq_iff_eq_add, ← convex_measure_eq_lem_820 (.convex_measure_prop_of_measurable_lem_4 hE.compl) (.convex_measure_prop_of_measurable_lem_4 hE), Set.indicator_compl_add_self, convex_measure_eq_lem_1424]
private theorem measurable_supp_mem_lem (hE : MeasurableSet E) : IsSubmoduleAbsExistsPred2 (convexMeasureDef_516 C (E.indicator (1 : X → K))) = C.cell E := by
  rw [abs_ne_zero_lem_332 (.convex_measure_prop_of_measurable_lem_4 hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem convex_measure_eq_of_measurable_lem_110 (hf : ConvexMeasureCellNs f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    convexMeasureDef_516 C f * convexMeasureDef_516 C (E.indicator 1) = k • convexMeasureDef_516 C (E.indicator 1) := by
  rw [← convex_measure_eq_lem_3192 hf (.convex_measure_prop_of_measurable_lem_4 hE), ← abs_ne_zero_lem_56 k (.convex_measure_prop_of_measurable_lem_4 hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem convex_measure_eq_lem_5336 {β : Type} {q : X → β} (hq : ConvexMeasureCellNs q) {u v : TensorLiouvilleTellNs M}
    (h : ∀ k, u * convexMeasureDef_516 C ((q ⁻¹' {k}).indicator 1) = v * convexMeasureDef_516 C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  ConvexMeasureLineNs.convex_measure_eq_lem_4366 ((iSup_congr fun k => measurable_supp_mem_lem (hq.measurable_exp_eq_of_cont_lem_2 k)).trans (ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_104 C hq.measurable_exp_eq_of_cont_lem_2 hq.card_le_of_mvpoly_poly_lem_20)) h
end h_step_hyp_35964

private theorem tendsto_sum_mem_lem_2 (hf : ConvexMeasureCellNs f) : Tendsto (fun s : Finset K =>
    ConvexMeasureNs826.artinGaloisDef_56 (convexMeasureDef_516 C f - ∑ k ∈ s, k • convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun s => ?_) (ConvexMeasureLineNs.tendsto_eq_of_measurable_lem_4 C hf.measurable_exp_eq_of_cont_lem_2 hf.card_le_of_mvpoly_poly_lem_20)
  have measurable_exp_eq_of_cont_lem_2 := (hf.measurable_eq_lem_2 (s : Set K)).compl
  have IsCombinatoricsGraphLtPred14 : convexMeasureDef_516 C f - ∑ k ∈ s, k • convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1) =
      convexMeasureDef_516 C f * convexMeasureDef_516 C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := convex_measure_eq_lem_5336 hf fun j => by
    have zero : convexMeasureDef_516 C ((∅ : Set X).indicator (1 : X → K)) = 0 := convex_measure_iff_lem_114.1 ((measurable_supp_mem_lem .empty).trans C.measurable_le_lem_26)
    have matrix_linear_eq_zero_lem_1342 : ∀ k ≠ j, k • convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1) * convexMeasureDef_516 C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, convex_measure_eq_of_measurable_lem_50 (hf.measurable_exp_eq_of_cont_lem_2 k) (hf.measurable_exp_eq_of_cont_lem_2 j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, convex_measure_eq_of_measurable_lem_50 measurable_exp_eq_of_cont_lem_2 (hf.measurable_exp_eq_of_cont_lem_2 j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => matrix_linear_eq_zero_lem_1342 k, smul_mul_assoc, convex_measure_eq_of_measurable_lem_150 (hf.measurable_exp_eq_of_cont_lem_2 j),
        convex_measure_eq_of_measurable_lem_110 hf (hf.measurable_exp_eq_of_cont_lem_2 j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => matrix_linear_eq_zero_lem_1342 k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [IsCombinatoricsGraphLtPred14, ← measurable_supp_mem_lem (K := K) measurable_exp_eq_of_cont_lem_2]
  exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2
private theorem convex_measure_le_lem_2390 (hf : ConvexMeasureCellNs f) {S T : M.Sub Unit}
    (h : ∀ k, S.matrixLinearDef_58 (convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.matrixLinearDef_58 (convexMeasureDef_516 C f) ≤ T :=
  ConvexMeasureLineNs.convex_measure_le_of_tendsto_lem_14 (tendsto_sum_mem_lem_2 hf) fun _ =>
    CoreArithmeticNs170.Sub.sum_le_lem_1514 fun k _ => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 k _ S).trans (h k)
private theorem measurable_iff_lem_4 {S : M.Sub Unit} :
    C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → Stab (convexMeasureDef_516 C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← measurable_supp_mem_lem (K := K) hE, ← measurable_supp_mem_lem (K := K) hE.compl, ← convex_measure_eq_of_measurable_lem_88 hE]
    exact (CoreArithmeticNs170.matrix_linear_iff_lem_518 (convex_measure_eq_of_measurable_lem_150 hE) S).symm
theorem convex_measure_eq_lem_5656 {S : M.Sub Unit} (hS : C.ConvexMeasureShiftNs2 S) (f : X → K) : Stab (convexMeasureDef_516 C f) S := by
  by_cases hf : ConvexMeasureCellNs f
  · exact convex_measure_le_lem_2390 hf fun k => measurable_iff_lem_4.1 hS _ (hf.measurable_exp_eq_of_cont_lem_2 k)
  · exact abs_eq_zero_lem_230 (C := C) hf ▸ Stab.mvpoly_poly_eq_lem_20 S
theorem measurable_eq_lem_234 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (convexMeasureDef_516 C (E.indicator 1)) S) : C.ConvexMeasureShiftNs2 S :=
  measurable_iff_lem_4.2 h
private theorem convex_measure_prop_of_measurable_lem_44 {φ : TensorLiouvilleTellNs M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (convexMeasureDef_516 C f) φ := by
  by_cases hf : ConvexMeasureCellNs f
  · refine convex_measure_eq_lem_5336 (C := C) hf fun k => ?_
    have comm : Commute (convexMeasureDef_516 C ((f ⁻¹' {k}).indicator 1)) φ := ConvexMeasureLineNs.convex_measure_eq_lem_6500 (convex_measure_eq_of_measurable_lem_150 (hf.measurable_exp_eq_of_cont_lem_2 k))
      (by rw [measurable_supp_mem_lem (hf.measurable_exp_eq_of_cont_lem_2 k)]; exact h _ (hf.measurable_exp_eq_of_cont_lem_2 k))
      (by rw [convex_measure_eq_of_measurable_lem_88 (hf.measurable_exp_eq_of_cont_lem_2 k), measurable_supp_mem_lem (hf.measurable_exp_eq_of_cont_lem_2 k).compl]; exact h _ (hf.measurable_exp_eq_of_cont_lem_2 k).compl)
    have const := convex_measure_eq_of_measurable_lem_110 (C := C) hf (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact abs_eq_zero_lem_230 (C := C) hf ▸ Commute.zero_left _
private theorem convex_measure_eq_of_measurable_lem_98 (ψ : TensorLiouvilleTellNs M →ₐ[K] TensorLiouvilleTellNs M') {C' : ConvexMeasureNs992 Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → IsSubmoduleAbsExistsPred2 (ψ (convexMeasureDef_516 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : ConvexMeasureCellNs f) :
    ψ (convexMeasureDef_516 C f) = convexMeasureDef_516 C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (convexMeasureDef_516 C (E.indicator 1)) = convexMeasureDef_516 C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    CoreArithmeticNs170.matrix_linear_eq_lem_4580 (by rw [← map_mul, convex_measure_eq_of_measurable_lem_150 hE]) (convex_measure_eq_of_measurable_lem_150 (hh hE)) ((cell E hE).trans (measurable_supp_mem_lem (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, convex_measure_eq_of_measurable_lem_88 hE, map_one, convex_measure_eq_of_measurable_lem_88 (hh hE)]
        exact (cell _ hE.compl).trans (measurable_supp_mem_lem (hh hE).compl).symm)
  refine convex_measure_eq_lem_5336 (C := C') (hf.comp hh) fun k => ?_
  rw [convex_measure_eq_of_measurable_lem_110 (hf.comp hh) ((hf.comp hh).measurable_exp_eq_of_cont_lem_2 k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.measurable_exp_eq_of_cont_lem_2 k),
    ← map_mul, convex_measure_eq_of_measurable_lem_110 hf (hf.measurable_exp_eq_of_cont_lem_2 k) fun _ hx => hx, _root_.map_smul]
private theorem convex_measure_eq_of_measurable_lem_76 {C' : ConvexMeasureNs992 Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : ConvexMeasureCellNs f) : convexMeasureDef_516 C f = convexMeasureDef_516 C' (f ∘ h) :=
  convex_measure_eq_of_measurable_lem_98 (AlgHom.id K _) hh (fun E hE => (measurable_supp_mem_lem hE).trans (cell E hE)) hf
theorem convex_measure_prop_of_measurable_lem_14 {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurable_exp_eq_of_cont_lem_2 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le measurable_exp_eq_of_cont_lem_2
  refine fun a => convex_measure_le_lem_2390 ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine ConvexMeasureLineNs.convex_measure_le_of_tendsto_lem_14 (squeeze_zero (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [abs_ne_lem_70 (.convex_measure_prop_of_measurable_lem_4 (le _ (hf' k))) (.convex_measure_prop_of_measurable_lem_4 (measurable_exp_eq_of_cont_lem_2 _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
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
  obtain ⟨C₀, coord, polynomial_rings_prop_lem_2038⟩ := comm.convex_measure_eq_lem_7418
  let C := C₀.tensorLiouvilleDef_10 (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have deriv_norm_integral_le_lem_2 : ∀ a, C.cell (Set.Iic (-a)) = n.deriv_norm_integral_le_lem_2.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_).symm, fun a => ⟨up a, deriv_norm_integral_le_lem_2 a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.measurable_eq_fld_4 _ measurableSet_Ici]
  · refine (n.matrix_linear_eq_lem_3368.convex_measure_iff_lem_22 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← deriv_norm_integral_le_lem_2, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact ConvexMeasureLineNs.convex_measure_le_of_measurable_lem_56 C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact polynomial_rings_prop_lem_2038 S (fun _ => h) _ (measurable_pi_apply () hE)
def card_le_lem_4 : ConvexMeasureNs992 ℝ (M.Sub Unit) := n.convex_measure_eq_lem_7418.choose
private theorem convex_measure_eq_lem_5030 (a : ℝ) : n.card_le_lem_4.cell (Set.Ici a) = n.up.step a := (n.convex_measure_eq_lem_7418.choose_spec.2.1 a).1
private theorem convex_measure_eq_lem_5820 (a : ℝ) : n.card_le_lem_4.cell (Set.Iic (-a)) = n.deriv_norm_integral_le_lem_2.step a :=
  (n.convex_measure_eq_lem_7418.choose_spec.2.1 a).2
private theorem convex_measure_iff_lem_330 (a : ℝ) : n.card_le_lem_4.cell (Set.Iic a) = n.deriv_norm_integral_le_lem_2.step (-a) := by rw [← convex_measure_eq_lem_5820, neg_neg]
private theorem measurable_iff_lem_2 {S : M.Sub Unit} : n.card_le_lem_4.ConvexMeasureShiftNs2 S ↔ n.ConvexMeasureShiftNs2 S := n.convex_measure_eq_lem_7418.choose_spec.2.2 S
private theorem convex_measure_eq_of_measurable_lem_156 {C : ConvexMeasureNs992 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (deriv_norm_integral_le_lem_2 : ∀ a, C.cell (Set.Iic a) = n.deriv_norm_integral_le_lem_2.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.card_le_lem_4.cell E = C.cell E :=
  ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_126 (fun a => (n.convex_measure_eq_lem_5030 a).trans (up a).symm) (fun a => (n.convex_measure_iff_lem_330 a).trans (deriv_norm_integral_le_lem_2 a).symm) hE
def polynomial_rings_eq_lem_74 (f : ℝ → K) : TensorLiouvilleTellNs M := convexMeasureDef_516 n.card_le_lem_4 f
def ConvexMeasureCellNs6 (φ : TensorLiouvilleTellNs M) : Prop := ∀ f, Commute (n.polynomial_rings_eq_lem_74 f) φ
def map {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (n : ConvexMeasureCellNs8 M) : ConvexMeasureCellNs8 M' :=
  ⟨artin_galois_eq_lem_1890 h n.up, artin_galois_eq_lem_1890 h n.deriv_norm_integral_le_lem_2, ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ n.matrix_linear_eq_lem_3368⟩
theorem convex_measure_eq_lem_1686 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (f : ℝ → K) :
    convexMeasureDef_478 Φ (n.polynomial_rings_eq_lem_74 f) = (n.map h).polynomial_rings_eq_lem_74 f := by
  by_cases hf : ConvexMeasureCellNs f
  · refine convex_measure_eq_of_measurable_lem_98 (convexMeasureDef_478 Φ) measurable_id (fun E hE => ?_) hf
    rw [IsSubmoduleAbsExistsPred2, ← Φ.matrix_linear_eq_lem_13016, ← convex_measure_eq_lem_1286, ← IsSubmoduleAbsExistsPred2, measurable_supp_mem_lem hE]
    exact ((n.map h).convex_measure_eq_of_measurable_lem_156 (C := n.card_le_lem_4.IsTensorLiouvilleEqPred8 (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.convex_measure_eq_lem_5030 a)) (fun a => congrArg (Φ.app Unit) (n.convex_measure_iff_lem_330 a)) hE).symm
  · rw [polynomial_rings_eq_lem_74, polynomial_rings_eq_lem_74, abs_eq_zero_lem_230 hf, abs_eq_zero_lem_230 hf, map_zero]
theorem convex_measure_eq_lem_7636 (f : ℝ → K) : n.mvpoly_poly_eq_lem_14.polynomial_rings_eq_lem_74 f = n.polynomial_rings_eq_lem_74 fun a => f (-a) := by
  by_cases hf : ConvexMeasureCellNs f
  · refine convex_measure_eq_of_measurable_lem_76 measurable_neg (fun E hE => n.mvpoly_poly_eq_lem_14.convex_measure_eq_of_measurable_lem_156 (C := n.card_le_lem_4.tensorLiouvilleDef_10 _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.card_le_lem_4.cell (Set.ext fun b => le_neg)).trans (n.convex_measure_eq_lem_5820 a)
    · exact (congrArg n.card_le_lem_4.cell (Set.ext fun b => neg_le)).trans (n.convex_measure_eq_lem_5030 (-a))
  · have hf' : ¬ ConvexMeasureCellNs fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [polynomial_rings_eq_lem_74, polynomial_rings_eq_lem_74, abs_eq_zero_lem_230 hf, abs_eq_zero_lem_230 hf']
theorem convex_measure_eq_lem_898 (a : ℝ) : IsSubmoduleAbsExistsPred2 (n.polynomial_rings_eq_lem_74 ((Set.Ici a).indicator 1)) = n.up.step a :=
  (measurable_supp_mem_lem measurableSet_Ici).trans (n.convex_measure_eq_lem_5030 a)
theorem convex_measure_eq_lem_1058 (a : ℝ) : IsSubmoduleAbsExistsPred2 (n.polynomial_rings_eq_lem_74 ((Set.Iic (-a)).indicator 1)) = n.deriv_norm_integral_le_lem_2.step a :=
  (measurable_supp_mem_lem measurableSet_Iic).trans (n.convex_measure_eq_lem_5820 a)
variable {n m}
theorem convex_measure_iff_lem_206 {S : M.Sub Unit} (h : n.ConvexMeasureShiftNs2 S) (f : ℝ → K) : Stab (n.polynomial_rings_eq_lem_74 f) S :=
  convex_measure_eq_lem_5656 (n.measurable_iff_lem_2.2 h) f
theorem convex_measure_iff_lem_92 {φ : TensorLiouvilleTellNs M} : n.ConvexMeasureCellNs6 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.deriv_norm_integral_le_lem_2.step a) :=
  ⟨fun h => ⟨fun a => n.convex_measure_eq_lem_898 a ▸ ConvexMeasureLineNs.measurable_eq_lem_88 (h _),
      fun a => n.convex_measure_eq_lem_1058 a ▸ ConvexMeasureLineNs.measurable_eq_lem_88 (h _)⟩,
    fun h => convex_measure_prop_of_measurable_lem_44 fun _ => ConvexMeasureLineNs.convex_measure_prop_of_measurable_lem_62 n.card_le_lem_4 (fun a => (n.convex_measure_eq_lem_5030 a).symm ▸ h.1 a)
      fun a => (n.convex_measure_iff_lem_330 a).symm ▸ h.2 (-a)⟩
theorem convex_measure_eq_lem_7444 (h : n.WittSubspacePointsNs4 m.up) (h' : n.WittSubspacePointsNs4 m.deriv_norm_integral_le_lem_2) (f : ℝ → K) : n.ConvexMeasureCellNs6 (m.polynomial_rings_eq_lem_74 f) := by
  obtain ⟨up, deriv_norm_integral_le_lem_2⟩ := m.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 n.matrix_linear_eq_lem_3368 h h'
  exact convex_measure_iff_lem_92.2 ⟨fun a => convex_measure_iff_lem_206 (up a) f, fun a => convex_measure_iff_lem_206 (deriv_norm_integral_le_lem_2 a) f⟩
theorem ConvexMeasureCellNs6.mul {φ ψ : TensorLiouvilleTellNs M} (h : n.ConvexMeasureCellNs6 φ) (h' : n.ConvexMeasureCellNs6 ψ) : n.ConvexMeasureCellNs6 (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem ConvexMeasureCellNs6.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs M)ˣ} (h : n.ConvexMeasureCellNs6 u.1) : n.ConvexMeasureCellNs6 u⁻¹.1 := fun f => (h f).units_inv_right
theorem ConvexMeasureCellNs6.convex_measure_eq_lem_4796 {φ : TensorLiouvilleTellNs M} (h : n.ConvexMeasureCellNs6 φ) {S : M.Sub Unit} (hS : n.ConvexMeasureShiftNs2 S) : n.ConvexMeasureShiftNs2 (S.matrixLinearDef_58 φ) := by
  refine n.measurable_iff_lem_2.1 (measurable_eq_lem_234 fun E _ => ?_)
  rw [Stab, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, ← polynomial_rings_eq_lem_74, (h _).eq, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ (convex_measure_iff_lem_206 hS _)
theorem ConvexMeasureCellNs6.polynomial_rings_prop_lem_2038 {u : (TensorLiouvilleTellNs M)ˣ} (h : n.ConvexMeasureCellNs6 u.1) {x : M.F} (hx : n.WittSubspacePointsNs4 x) : n.WittSubspacePointsNs4 (convexMeasureDef_274 u • x) :=
  fun a => h.convex_measure_eq_lem_4796 (hx a)
theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_7458 {u : (TensorLiouvilleTellNs M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : convexMeasureDef_274 u • x = x :=
  FilteredRingGrading.ext (funext fun a => ConvexMeasureNs826.core_arithmetic_le_lem_3452 (h a) (convex_measure_prop_lem_414 u _).ge)

variable (n)
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_80 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem convex_measure_eq_lem_5426 (p D : ℕ) : ConvexMeasureCellNs (convexMeasureDef_80 p D) := .measurable_eq_lem_4 (measurable_id.mul_const _).floor
theorem convex_measure_eq_lem_6140 (p D : ℕ) (s t : Kˣ) : (n.polynomial_rings_eq_lem_74 fun a => ((s * t : Kˣ) : K) ^ convexMeasureDef_80 p D a) =
    (n.polynomial_rings_eq_lem_74 fun a => (s : K) ^ convexMeasureDef_80 p D a) * n.polynomial_rings_eq_lem_74 fun a => (t : K) ^ convexMeasureDef_80 p D a := by
  rw [polynomial_rings_eq_lem_74, polynomial_rings_eq_lem_74, polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_3192 ((convex_measure_eq_lem_5426 p D).map ((s : K) ^ ·)) ((convex_measure_eq_lem_5426 p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem convex_measure_eq_lem_3476 (p D : ℕ) : (n.polynomial_rings_eq_lem_74 fun a => ((1 : Kˣ) : K) ^ convexMeasureDef_80 p D a) = 1 :=
  (congrArg n.polynomial_rings_eq_lem_74 (funext fun _ => one_zpow _)).trans convex_measure_eq_lem_1424
def tor (p D : ℕ) : Kˣ →* (TensorLiouvilleTellNs M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.polynomial_rings_eq_lem_74 fun a => (t : K) ^ convexMeasureDef_80 p D a
    map_one' := n.convex_measure_eq_lem_3476 p D
    map_mul' := n.convex_measure_eq_lem_6140 p D }
theorem convex_measure_eq_lem_6262 (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.polynomial_rings_eq_lem_74 fun a => (t : K) ^ convexMeasureDef_80 p D a := rfl
def card_abs_prod_le_lem (p D : ℕ) (i : ℤ) : TensorLiouvilleTellNs M := n.polynomial_rings_eq_lem_74 ({a | convexMeasureDef_80 p D a = i}.indicator 1)
private theorem convex_measure_eq_lem_3536 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    convexMeasureDef_80 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, convexMeasureDef_80, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem convex_measure_ne_zero_lem_214 (p D : ℕ) (i : ℤ) : IsSubmoduleAbsExistsPred2 (n.card_abs_prod_le_lem p D i) = n.card_le_lem_4.cell (convexMeasureDef_80 p D ⁻¹' {i}) :=
  measurable_supp_mem_lem ((convex_measure_eq_lem_5426 p D).measurable_exp_eq_of_cont_lem_2 i)
private theorem convex_measure_eq_lem_5122 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (n.card_abs_prod_le_lem p D i)) := by
  refine (n.up.convex_measure_eq_lem_6446 (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : convexMeasureDef_80 p D ⁻¹' {i} = convexMeasureDef_80 p D ⁻¹' Set.Ici i \ convexMeasureDef_80 p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have measurable_exp_eq_of_cont_lem_2 := (convex_measure_eq_lem_5426 p D).measurable_eq_lem_2
  rw [convex_measure_ne_zero_lem_214, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, n.card_le_lem_4.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (measurable_exp_eq_of_cont_lem_2 _),
    ← n.card_le_lem_4.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 _), ← n.card_le_lem_4.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 _), convex_measure_eq_lem_3536 hp, convex_measure_eq_lem_3536 hp,
    convex_measure_eq_lem_5030, convex_measure_eq_lem_5030, div_eq_mul_inv, div_eq_mul_inv]
theorem convex_measure_eq_lem_7204 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : CoreArithmeticNs506 M, (∀ i, G.π i = n.card_abs_prod_le_lem p D i) ∧
    (∀ φ : ℤ → K, G.polynomial_rings_eq_lem_74 φ = n.polynomial_rings_eq_lem_74 fun a => φ (convexMeasureDef_80 p D a)) ∧ (∀ i : ℤ, G.suppSumProdDef i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.core_arithmetic_le_lem_36 i = ⨆ b > -(i / (p : ℝ) ^ D), n.deriv_norm_integral_le_lem_2.step b := by
  have simp := convex_measure_eq_lem_5426 p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, IsSubmoduleAbsExistsPred2 (n.card_abs_prod_le_lem p D l) = n.card_le_lem_4.cell (convexMeasureDef_80 p D ⁻¹' T) := fun T => by
    simp only [convex_measure_ne_zero_lem_214]
    exact (ConvexMeasureLineNs.convex_measure_mem_of_measurable_lem_2 n.card_le_lem_4 simp.measurable_exp_eq_of_cont_lem_2 simp.card_le_of_mvpoly_poly_lem_20 T).symm
  let G : CoreArithmeticNs506 M :=
    { π := n.card_abs_prod_le_lem p D
      idem i := convex_measure_eq_of_measurable_lem_150 (simp.measurable_exp_eq_of_cont_lem_2 i)
      matrix_linear_eq_zero_lem_1342 i j hij := convex_measure_iff_lem_114.1 <| (congrArg IsSubmoduleAbsExistsPred2 (convex_measure_eq_of_measurable_lem_50 (simp.measurable_exp_eq_of_cont_lem_2 i) (simp.measurable_exp_eq_of_cont_lem_2 j))).trans <| by
        rw [measurable_supp_mem_lem ((simp.measurable_exp_eq_of_cont_lem_2 i).inter (simp.measurable_exp_eq_of_cont_lem_2 j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.card_le_lem_4.measurable_le_lem_26]
      total := (iSup_congr (n.convex_measure_ne_zero_lem_214 p D)).trans (ConvexMeasureLineNs.convex_measure_eq_of_measurable_lem_104 n.card_le_lem_4 simp.measurable_exp_eq_of_cont_lem_2 simp.card_le_of_mvpoly_poly_lem_20)
      sq := n.convex_measure_eq_lem_5122 hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.convex_measure_eq_lem_644 fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.convex_measure_eq_lem_7614]
    exact (convex_measure_eq_of_measurable_lem_110 (simp.map φ) (simp.measurable_exp_eq_of_cont_lem_2 i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [convex_measure_eq_lem_3536 hp, convex_measure_eq_lem_5030])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, convex_measure_eq_lem_3536 hp, Set.compl_Ici, ConvexMeasureLineNs.convex_measure_eq_lem_3320]
    simp only [convex_measure_eq_lem_5820]
theorem convex_measure_eq_lem_3018 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.convex_measure_eq_lem_1686 h _)
end ConvexMeasureCellNs8

structure ConvexMeasureCellNs2 (C : ConvexMeasureNs992 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurable_exp_eq_of_cont_lem_2 : Measurable h
  mem : MemLp h 2 C.ν
def IsAbsLePred24 {C : ConvexMeasureNs992 X (M.Sub Unit)} {h : X → ℝ} (hh : ConvexMeasureCellNs2 C h) : ConvexMeasureCellNs8 M :=
  ⟨C.core_arithmetic_eq_of_matrix_lem_476 (hh.mem.toLp h), C.core_arithmetic_eq_of_matrix_lem_476 (-hh.mem.toLp h), C.convex_measure_eq_lem_7482 _⟩
section
variable {C : ConvexMeasureNs992 X (M.Sub Unit)} {h : X → ℝ} (hh : ConvexMeasureCellNs2 C h)
private theorem abs_le_lem_482 (a : ℝ) : (IsAbsLePred24 hh).up.step a = C.cell {x | a ≤ h x} :=
  C.abs_le_of_measurable_lem_14 _ hh.measurable_exp_eq_of_cont_lem_2 hh.mem.coeFn_toLp a
private theorem abs_le_lem_922 (a : ℝ) : (IsAbsLePred24 hh).deriv_norm_integral_le_lem_2.step a = C.cell {x | a ≤ -h x} :=
  C.abs_le_of_measurable_lem_14 _ hh.measurable_exp_eq_of_cont_lem_2.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem convex_measure_eq_lem_5126 {f : ℝ → K} (hf : ConvexMeasureCellNs f) : (IsAbsLePred24 hh).polynomial_rings_eq_lem_74 f = convexMeasureDef_516 C (f ∘ h) :=
  convex_measure_eq_of_measurable_lem_76 hh.measurable_exp_eq_of_cont_lem_2 (fun _ => (IsAbsLePred24 hh).convex_measure_eq_of_measurable_lem_156 (C := C.tensorLiouvilleDef_10 h hh.measurable_exp_eq_of_cont_lem_2) (fun a => (abs_le_lem_482 hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (abs_le_lem_922 hh (-a)).symm) hf
theorem convex_measure_eq_of_abs_lem_16 {n : ConvexMeasureCellNs8 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.deriv_norm_integral_le_lem_2.step a) : IsAbsLePred24 hh = n :=
  ConvexMeasureCellNs8.ext (FilteredRingGrading.ext (funext fun a => (abs_le_lem_482 hh a).trans (h₁ a)))
    (FilteredRingGrading.ext (funext fun a => (abs_le_lem_922 hh a).trans (h₂ a)))
end

end PlacedTensorLiouville.MatrixLinearNs1650
