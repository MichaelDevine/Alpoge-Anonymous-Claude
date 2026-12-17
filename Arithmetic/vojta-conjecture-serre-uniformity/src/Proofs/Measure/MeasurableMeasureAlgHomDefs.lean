module

public import Proofs.Measure.MeasureAlgHomSubgroup
public import Proofs.Measure.MeasureFilterEnnrealLe2
import Proofs.Measure.MeasurableMeasureTendstoEq
import Proofs.Measure.MeasurableMeasureIntegrable25
import Proofs.Measure.MeasureIntegrableIntegral28

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure AuxNs3632 {β : Type} (f : X → β) : Prop where
  aux_sym_8596 : ∀ k, MeasurableSet (f ⁻¹' {k})
  aux_sym_4293 : (Set.range f).Countable
namespace AuxNs3632
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem aux_lem_309 (hf : AuxNs3632 f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  MeasurableMeasureNs6.measurable_lem hf.aux_sym_8596 hf.aux_sym_4293 T
theorem const (k : β) : AuxNs3632 fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : AuxNs3632 f) {h : Y → X} (hh : Measurable h) : AuxNs3632 (f ∘ h) :=
  ⟨fun k => hh (hf.aux_sym_8596 k), hf.aux_sym_4293.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : AuxNs3632 f) (φ : β → γ) : AuxNs3632 fun x => φ (f x) :=
  ⟨fun k => hf.aux_lem_309 (φ ⁻¹' {k}), (hf.aux_sym_4293.image φ).mono (Set.range_comp φ f).le⟩
private theorem aux_sym_352 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : AuxNs3632 fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.aux_sym_8596 k.1).inter (hg.aux_sym_8596 k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.aux_sym_4293.prod hg.aux_sym_4293).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : AuxNs3632 f) (hg : AuxNs3632 g) (φ : β → γ → δ) : AuxNs3632 fun x => φ (f x) (g x) :=
  (hf.aux_sym_352 hg).map fun k => φ k.1 k.2
theorem aux_lem_555 {h : X → ℤ} (hh : Measurable h) : AuxNs3632 h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem aux_decl_155 {E : Set X} (hE : MeasurableSet E) : AuxNs3632 (E.indicator (1 : X → K)) := by
  classical
  have prop : AuxNs3632 fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end AuxNs3632

section Cell
variable (C : AuxNs3234 X (M.Sub Unit))
private theorem aux_lem_233 {e : Set X → aux_sym_340 M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → aux_decl_375 (e E) = C.cell E) {f : X → K} (hf : AuxNs3632 f) :
    ∃ u : aux_sym_340 M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := aux_sym_3844.tendsto_nhds_mem_lem_4 (fun k => k • e (f ⁻¹' {k}))
    ((MeasurableMeasureNs6.of_measurable_measure_lem_3 C.ν hf.aux_sym_8596).of_nonneg_of_le (fun _ => aux_sym_3844.aux_le_lem_4858 _) fun k =>
      (aux_sym_3844.aux_le_lem_1915 ((AuxStruct26.Sub.aux_le_lem_2718 k _ ⊤).trans (image _ (hf.aux_sym_8596 k)).le)).trans
        (C.measurable_fld_7 _ (hf.aux_sym_8596 k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (eq_zero_of_tendsto_eventually_lem_2 hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := aux_iff_lem_715.1 ((image _ .empty).trans C.aux_eq_lem_8136)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.aux_sym_8596 k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.aux_sym_8596 j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (aux_sym_3844.aux_le_lem_6613 _ _).1
theorem aux_ne_zero_lem_1105 : ∃ F : (X → K) → aux_sym_340 M, F 1 = 1 ∧
    (∀ f g, AuxNs3632 f → AuxNs3632 g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, AuxNs3632 f → F (a • f) = a • F f) ∧
    (∀ f, AuxNs3632 f → aux_decl_375 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ AuxNs3632 f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := aux_sym_3844.measurable_iff_lem C
  choose u hu using fun f (hf : AuxNs3632 f) => aux_lem_233 C inter image hf
  let F : (X → K) → aux_sym_340 M := fun f => if hf : AuxNs3632 f then u f hf else 0
  have spec : ∀ {f}, AuxNs3632 f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, AuxNs3632 q → ⨆ k, aux_decl_375 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.aux_sym_8596 k)).trans (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem_2 C hq.aux_sym_8596 hq.aux_sym_4293)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have aux_sym_8596 := (hf.aux_sym_352 hg).aux_sym_8596
    have fst := fun k => spec hf k.1 _ (aux_sym_8596 k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (aux_sym_8596 k) fun _ hx => congrArg Prod.snd hx
    refine ⟨MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top (hf.aux_sym_352 hg)) fun k => ?_, MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top (hf.aux_sym_352 hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (aux_sym_8596 k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (aux_sym_8596 k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.aux_sym_8596 k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.aux_sym_8596 k) fun _ hx => congrArg (a * ·) hx
  · have cells := MeasurableMeasureNs6.i_sup_eq_of_measurable_lem C hf.aux_sym_8596 hf.aux_sym_4293 {0}ᶜ
    rw [aux_decl_375, ← top hf, aux_sym_3844.i_sup_eq_lem_75]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← aux_eq_lem_10447, spec hf k _ (hf.aux_sym_8596 k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, aux_iff_lem_715]
    · rw [MeasurableMeasureNs6.aux_lem_706 hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), aux_decl_375, image _ (hf.aux_sym_8596 k)]
def auxDef_8324 (f : X → K) : aux_sym_340 M := (aux_ne_zero_lem_1105 C).choose f
variable {C} {f g : X → K}
theorem aux_eq_lem_3111 : auxDef_8324 C 1 = 1 := (aux_ne_zero_lem_1105 C).choose_spec.1
theorem aux_eq_lem_7004 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : auxDef_8324 C (f * g) = auxDef_8324 C f * auxDef_8324 C g :=
  ((aux_ne_zero_lem_1105 C).choose_spec.2.1 f g hf hg).1
theorem aux_eq_lem_1786 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : auxDef_8324 C (f + g) = auxDef_8324 C f + auxDef_8324 C g :=
  ((aux_ne_zero_lem_1105 C).choose_spec.2.1 f g hf hg).2
theorem aux_eq_lem_2854 (a : K) (hf : AuxNs3632 f) : auxDef_8324 C (a • f) = a • auxDef_8324 C f := (aux_ne_zero_lem_1105 C).choose_spec.2.2.1 a f hf
theorem aux_ne_zero_lem_1193 (hf : AuxNs3632 f) : aux_decl_375 (auxDef_8324 C f) = C.cell {x | f x ≠ 0} := (aux_ne_zero_lem_1105 C).choose_spec.2.2.2.1 f hf
private theorem aux_eq_zero_lem_1103 (hf : ¬ AuxNs3632 f) : auxDef_8324 C f = 0 := (aux_ne_zero_lem_1105 C).choose_spec.2.2.2.2 f hf
theorem aux_ne_lem_233 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : aux_sym_3844.aux_sym_332 (auxDef_8324 C f - auxDef_8324 C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : AuxNs3632 (f - g) := hf.map₂ hg (· - ·)
  have sub : auxDef_8324 C f - auxDef_8324 C g = auxDef_8324 C (f - g) := by rw [sub_eq_iff_eq_add, ← aux_eq_lem_1786 simp hg, sub_add_cancel]
  rw [sub, ← aux_lem_28019, aux_ne_zero_lem_1193 simp, ← aux_sym_3844.aux_eq_lem_4150, C.measurable_fld_7 {x | (f - g) x ≠ 0} (simp.aux_lem_309 {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section h_step_31728
variable {E E' : Set X}
private theorem indicator_eq_of_measurable_lem (hE : MeasurableSet E) (h_step_42058 : MeasurableSet E') :
    auxDef_8324 C (E.indicator (1 : X → K)) * auxDef_8324 C (E'.indicator 1) = auxDef_8324 C ((E ∩ E').indicator 1) := by
  rw [← aux_eq_lem_7004 (.aux_decl_155 hE) (.aux_decl_155 h_step_42058), Set.inter_indicator_one]
private theorem indicator_eq_of_measurable_lem_7 (hE : MeasurableSet E) :
    auxDef_8324 C (E.indicator (1 : X → K)) * auxDef_8324 C (E.indicator 1) = auxDef_8324 C (E.indicator 1) := by
  rw [indicator_eq_of_measurable_lem hE hE, Set.inter_self]
private theorem indicator_eq_of_measurable_lem_4 (hE : MeasurableSet E) :
    1 - auxDef_8324 C (E.indicator (1 : X → K)) = auxDef_8324 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← aux_eq_lem_1786 (.aux_decl_155 hE.compl) (.aux_decl_155 hE), Set.indicator_compl_add_self, aux_eq_lem_3111]
private theorem indicator_eq_of_measurable_lem_2 (hE : MeasurableSet E) : aux_decl_375 (auxDef_8324 C (E.indicator (1 : X → K))) = C.cell E := by
  rw [aux_ne_zero_lem_1193 (.aux_decl_155 hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem indicator_eq_of_measurable_lem_5 (hf : AuxNs3632 f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    auxDef_8324 C f * auxDef_8324 C (E.indicator 1) = k • auxDef_8324 C (E.indicator 1) := by
  rw [← aux_eq_lem_7004 hf (.aux_decl_155 hE), ← aux_eq_lem_2854 k (.aux_decl_155 hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem eq_of_indicator_lem {β : Type} {q : X → β} (hq : AuxNs3632 q) {u v : aux_sym_340 M}
    (h : ∀ k, u * auxDef_8324 C ((q ⁻¹' {k}).indicator 1) = v * auxDef_8324 C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  MeasurableMeasureNs6.eq_of_i_sup_lem_2 ((iSup_congr fun k => indicator_eq_of_measurable_lem_2 (hq.aux_sym_8596 k)).trans (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem_2 C hq.aux_sym_8596 hq.aux_sym_4293)) h
end h_step_31728

private theorem tendsto_nhds_mem_lem_3 (hf : AuxNs3632 f) : Tendsto (fun s : Finset K =>
    aux_sym_3844.aux_sym_332 (auxDef_8324 C f - ∑ k ∈ s, k • auxDef_8324 C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun s => ?_) (MeasurableMeasureNs6.tendsto_nhds_of_measurable_lem_3 C hf.aux_sym_8596 hf.aux_sym_4293)
  have aux_sym_8596 := (hf.aux_lem_309 (s : Set K)).compl
  have aux_sym_5108 : auxDef_8324 C f - ∑ k ∈ s, k • auxDef_8324 C ((f ⁻¹' {k}).indicator 1) =
      auxDef_8324 C f * auxDef_8324 C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := eq_of_indicator_lem hf fun j => by
    have zero : auxDef_8324 C ((∅ : Set X).indicator (1 : X → K)) = 0 := aux_iff_lem_715.1 ((indicator_eq_of_measurable_lem_2 .empty).trans C.aux_eq_lem_8136)
    have aux_sym_8686 : ∀ k ≠ j, k • auxDef_8324 C ((f ⁻¹' {k}).indicator 1) * auxDef_8324 C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, indicator_eq_of_measurable_lem (hf.aux_sym_8596 k) (hf.aux_sym_8596 j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, indicator_eq_of_measurable_lem aux_sym_8596 (hf.aux_sym_8596 j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => aux_sym_8686 k, smul_mul_assoc, indicator_eq_of_measurable_lem_7 (hf.aux_sym_8596 j),
        indicator_eq_of_measurable_lem_5 hf (hf.aux_sym_8596 j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => aux_sym_8686 k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [aux_sym_5108, ← indicator_eq_of_measurable_lem_2 (K := K) aux_sym_8596]
  exact (aux_sym_3844.aux_le_lem_6613 _ _).2
private theorem le_of_indicator_lem (hf : AuxNs3632 f) {S T : M.Sub Unit}
    (h : ∀ k, S.linearMapDef_4 (auxDef_8324 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.linearMapDef_4 (auxDef_8324 C f) ≤ T :=
  MeasurableMeasureNs6.le_of_tendsto_nhds_lem_6 (tendsto_nhds_mem_lem_3 hf) fun _ =>
    AuxStruct26.Sub.sum_le_of_finset_lem_125 fun k _ => (AuxStruct26.Sub.aux_le_lem_2718 k _ S).trans (h k)
private theorem measurable_indicator_iff_lem {S : M.Sub Unit} :
    C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → Stab (auxDef_8324 C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← indicator_eq_of_measurable_lem_2 (K := K) hE, ← indicator_eq_of_measurable_lem_2 (K := K) hE.compl, ← indicator_eq_of_measurable_lem_4 hE]
    exact (AuxStruct26.aux_iff_lem_872 (indicator_eq_of_measurable_lem_7 hE) S).symm
theorem aux_lem_24963 {S : M.Sub Unit} (hS : C.AuxNs6352 S) (f : X → K) : Stab (auxDef_8324 C f) S := by
  by_cases hf : AuxNs3632 f
  · exact le_of_indicator_lem hf fun k => measurable_indicator_iff_lem.1 hS _ (hf.aux_sym_8596 k)
  · exact aux_eq_zero_lem_1103 (C := C) hf ▸ Stab.aux_sym_256 S
theorem of_measurable_indicator_lem_2 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (auxDef_8324 C (E.indicator 1)) S) : C.AuxNs6352 S :=
  measurable_indicator_iff_lem.2 h
private theorem of_measurable_lem_16 {φ : aux_sym_340 M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (auxDef_8324 C f) φ := by
  by_cases hf : AuxNs3632 f
  · refine eq_of_indicator_lem (C := C) hf fun k => ?_
    have comm : Commute (auxDef_8324 C ((f ⁻¹' {k}).indicator 1)) φ := MeasurableMeasureNs6.aux_lem_28205 (indicator_eq_of_measurable_lem_7 (hf.aux_sym_8596 k))
      (by rw [indicator_eq_of_measurable_lem_2 (hf.aux_sym_8596 k)]; exact h _ (hf.aux_sym_8596 k))
      (by rw [indicator_eq_of_measurable_lem_4 (hf.aux_sym_8596 k), indicator_eq_of_measurable_lem_2 (hf.aux_sym_8596 k).compl]; exact h _ (hf.aux_sym_8596 k).compl)
    have const := indicator_eq_of_measurable_lem_5 (C := C) hf (hf.aux_sym_8596 k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact aux_eq_zero_lem_1103 (C := C) hf ▸ Commute.zero_left _
private theorem eq_of_measurable_alg_hom_lem (ψ : aux_sym_340 M →ₐ[K] aux_sym_340 M') {C' : AuxNs3234 Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → aux_decl_375 (ψ (auxDef_8324 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : AuxNs3632 f) :
    ψ (auxDef_8324 C f) = auxDef_8324 C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (auxDef_8324 C (E.indicator 1)) = auxDef_8324 C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    AuxStruct26.aux_eq_lem_5428 (by rw [← map_mul, indicator_eq_of_measurable_lem_7 hE]) (indicator_eq_of_measurable_lem_7 (hh hE)) ((cell E hE).trans (indicator_eq_of_measurable_lem_2 (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, indicator_eq_of_measurable_lem_4 hE, map_one, indicator_eq_of_measurable_lem_4 (hh hE)]
        exact (cell _ hE.compl).trans (indicator_eq_of_measurable_lem_2 (hh hE).compl).symm)
  refine eq_of_indicator_lem (C := C') (hf.comp hh) fun k => ?_
  rw [indicator_eq_of_measurable_lem_5 (hf.comp hh) ((hf.comp hh).aux_sym_8596 k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.aux_sym_8596 k),
    ← map_mul, indicator_eq_of_measurable_lem_5 hf (hf.aux_sym_8596 k) fun _ hx => hx, _root_.map_smul]
private theorem eq_of_measurable_lem_11 {C' : AuxNs3234 Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : AuxNs3632 f) : auxDef_8324 C f = auxDef_8324 C' (f ∘ h) :=
  eq_of_measurable_alg_hom_lem (AlgHom.id K _) hh (fun E hE => (indicator_eq_of_measurable_lem_2 hE).trans (cell E hE)) hf
theorem of_measurable_indicator_lem {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (aux_sym_8596 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, AuxNs4561 (auxDef_8324 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : AuxNs4561 (auxDef_8324 C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le aux_sym_8596
  refine fun a => le_of_indicator_lem ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine MeasurableMeasureNs6.le_of_tendsto_nhds_lem_6 (squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [aux_ne_lem_233 (.aux_decl_155 (le _ (hf' k))) (.aux_decl_155 (aux_sym_8596 _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure AuxNs5727 (M : aux_sym_3844.{0} K) where
  up : M.F
  aux_sym_9054 : M.F
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 up aux_sym_9054

namespace AuxNs5727
variable (n m : AuxNs5727 M)
def aux_sym_191 : AuxNs5727 M := ⟨n.aux_sym_9054, n.up, n.aux_sym_2786.symm⟩
abbrev AuxNs6352 (S : M.Sub Unit) : Prop := aux_sym_6440.AuxNs6352 n.up n.aux_sym_9054 S
abbrev AuxNs5301 (x : M.F) : Prop := aux_sym_6440.AuxNs5301 n.up n.aux_sym_9054 x
theorem aux_lem_32137 : ∃ C : AuxNs3234 ℝ (M.Sub Unit), C.ν = n.up.aux_decl_3 ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.aux_sym_9054.step a) ∧
    ∀ S, C.AuxNs6352 S ↔ n.AuxNs6352 S := by
  have comm : aux_sym_6440.AuxNs3561 (fun _ : Unit => n.up) fun _ => n.aux_sym_9054 :=
    ⟨fun _ => n.aux_sym_2786, fun _ _ => ⟨n.aux_sym_2786.aux_sym_5519, n.aux_sym_2786.aux_lem_6816⟩⟩
  obtain ⟨C₀, coord, aux_sym_10934⟩ := comm.aux_lem_32137
  let C := C₀.aux_sym_254 (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have aux_sym_9054 : ∀ a, C.cell (Set.Iic (-a)) = n.aux_sym_9054.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_).symm, fun a => ⟨up a, aux_sym_9054 a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.measurable_fld_7 _ measurableSet_Ici]
  · refine (n.aux_sym_2786.aux_iff_lem_110 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← aux_sym_9054, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact MeasurableMeasureNs6.le_of_measurable_lem_18 C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact aux_sym_10934 S (fun _ => h) _ (measurable_pi_apply () hE)
def aux_decl_89 : AuxNs3234 ℝ (M.Sub Unit) := n.aux_lem_32137.choose
private theorem aux_eq_lem_11116 (a : ℝ) : n.aux_decl_89.cell (Set.Ici a) = n.up.step a := (n.aux_lem_32137.choose_spec.2.1 a).1
private theorem aux_eq_lem_12727 (a : ℝ) : n.aux_decl_89.cell (Set.Iic (-a)) = n.aux_sym_9054.step a :=
  (n.aux_lem_32137.choose_spec.2.1 a).2
private theorem aux_eq_lem_15331 (a : ℝ) : n.aux_decl_89.cell (Set.Iic a) = n.aux_sym_9054.step (-a) := by rw [← aux_eq_lem_12727, neg_neg]
private theorem aux_iff_lem_870 {S : M.Sub Unit} : n.aux_decl_89.AuxNs6352 S ↔ n.AuxNs6352 S := n.aux_lem_32137.choose_spec.2.2 S
private theorem eq_of_measurable_lem_25 {C : AuxNs3234 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (aux_sym_9054 : ∀ a, C.cell (Set.Iic a) = n.aux_sym_9054.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.aux_decl_89.cell E = C.cell E :=
  MeasurableMeasureNs6.eq_of_measurable_lem_18 (fun a => (n.aux_eq_lem_11116 a).trans (up a).symm) (fun a => (n.aux_eq_lem_15331 a).trans (aux_sym_9054 a).symm) hE
def aux_sym_262 (f : ℝ → K) : aux_sym_340 M := auxDef_8324 n.aux_decl_89 f
def AuxNs4985 (φ : aux_sym_340 M) : Prop := ∀ f, Commute (n.aux_sym_262 f) φ
def map {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (n : AuxNs5727 M) : AuxNs5727 M' :=
  ⟨aux_sym_2222 h n.up, aux_sym_2222 h n.aux_sym_9054, aux_sym_3844.aux_lem_8935 _ _ n.aux_sym_2786⟩
theorem aux_eq_lem_3593 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (f : ℝ → K) :
    algHomDef_149 Φ (n.aux_sym_262 f) = (n.map h).aux_sym_262 f := by
  by_cases hf : AuxNs3632 f
  · refine eq_of_measurable_alg_hom_lem (algHomDef_149 Φ) measurable_id (fun E hE => ?_) hf
    rw [aux_decl_375, ← Φ.aux_eq_lem_15408, ← aux_eq_lem_2844, ← aux_decl_375, indicator_eq_of_measurable_lem_2 hE]
    exact ((n.map h).eq_of_measurable_lem_25 (C := n.aux_decl_89.aux_decl_402 (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.aux_eq_lem_11116 a)) (fun a => congrArg (Φ.app Unit) (n.aux_eq_lem_15331 a)) hE).symm
  · rw [aux_sym_262, aux_sym_262, aux_eq_zero_lem_1103 hf, aux_eq_zero_lem_1103 hf, map_zero]
theorem aux_eq_lem_16496 (f : ℝ → K) : n.aux_sym_191.aux_sym_262 f = n.aux_sym_262 fun a => f (-a) := by
  by_cases hf : AuxNs3632 f
  · refine eq_of_measurable_lem_11 measurable_neg (fun E hE => n.aux_sym_191.eq_of_measurable_lem_25 (C := n.aux_decl_89.aux_sym_254 _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.aux_decl_89.cell (Set.ext fun b => le_neg)).trans (n.aux_eq_lem_12727 a)
    · exact (congrArg n.aux_decl_89.cell (Set.ext fun b => neg_le)).trans (n.aux_eq_lem_11116 (-a))
  · have hf' : ¬ AuxNs3632 fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [aux_sym_262, aux_sym_262, aux_eq_zero_lem_1103 hf, aux_eq_zero_lem_1103 hf']
theorem indicator_eq_lem (a : ℝ) : aux_decl_375 (n.aux_sym_262 ((Set.Ici a).indicator 1)) = n.up.step a :=
  (indicator_eq_of_measurable_lem_2 measurableSet_Ici).trans (n.aux_eq_lem_11116 a)
theorem indicator_eq_lem_2 (a : ℝ) : aux_decl_375 (n.aux_sym_262 ((Set.Iic (-a)).indicator 1)) = n.aux_sym_9054.step a :=
  (indicator_eq_of_measurable_lem_2 measurableSet_Iic).trans (n.aux_eq_lem_12727 a)
variable {n m}
theorem aux_lem_17870 {S : M.Sub Unit} (h : n.AuxNs6352 S) (f : ℝ → K) : Stab (n.aux_sym_262 f) S :=
  aux_lem_24963 (n.aux_iff_lem_870.2 h) f
theorem aux_iff_lem_554 {φ : aux_sym_340 M} : n.AuxNs4985 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.aux_sym_9054.step a) :=
  ⟨fun h => ⟨fun a => n.indicator_eq_lem a ▸ MeasurableMeasureNs6.aux_lem_10027 (h _),
      fun a => n.indicator_eq_lem_2 a ▸ MeasurableMeasureNs6.aux_lem_10027 (h _)⟩,
    fun h => of_measurable_lem_16 fun _ => MeasurableMeasureNs6.of_measurable_lem_20 n.aux_decl_89 (fun a => (n.aux_eq_lem_11116 a).symm ▸ h.1 a)
      fun a => (n.aux_eq_lem_15331 a).symm ▸ h.2 (-a)⟩
theorem aux_lem_32259 (h : n.AuxNs5301 m.up) (h' : n.AuxNs5301 m.aux_sym_9054) (f : ℝ → K) : n.AuxNs4985 (m.aux_sym_262 f) := by
  obtain ⟨up, aux_sym_9054⟩ := m.aux_sym_2786.aux_lem_32928 n.aux_sym_2786 h h'
  exact aux_iff_lem_554.2 ⟨fun a => aux_lem_17870 (up a) f, fun a => aux_lem_17870 (aux_sym_9054 a) f⟩
theorem AuxNs4985.mul {φ ψ : aux_sym_340 M} (h : n.AuxNs4985 φ) (h' : n.AuxNs4985 ψ) : n.AuxNs4985 (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem AuxNs4985.aux_decl_130 {u : (aux_sym_340 M)ˣ} (h : n.AuxNs4985 u.1) : n.AuxNs4985 u⁻¹.1 := fun f => (h f).units_inv_right
theorem AuxNs4985.aux_sym_7104 {φ : aux_sym_340 M} (h : n.AuxNs4985 φ) {S : M.Sub Unit} (hS : n.AuxNs6352 S) : n.AuxNs6352 (S.linearMapDef_4 φ) := by
  refine n.aux_iff_lem_870.1 (of_measurable_indicator_lem_2 fun E _ => ?_)
  rw [Stab, ← AuxStruct26.Sub.aux_eq_lem_2636, ← aux_sym_262, (h _).eq, AuxStruct26.Sub.aux_eq_lem_2636]
  exact AuxStruct26.Sub.aux_le_lem_3456 φ (aux_lem_17870 hS _)
theorem AuxNs4985.aux_sym_10934 {u : (aux_sym_340 M)ˣ} (h : n.AuxNs4985 u.1) {x : M.F} (hx : n.AuxNs5301 x) : n.AuxNs5301 (auxDef_4375 u • x) :=
  fun a => h.aux_sym_7104 (hx a)
theorem _root_.aux_sym_4249.AuxNs4096.aux_eq_lem_16080 {u : (aux_sym_340 M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : auxDef_4375 u • x = x :=
  aux_sym_6440.ext (funext fun a => aux_sym_3844.aux_eq_lem_8229 (h a) (aux_eq_lem_3998 u _).ge)

variable (n)
def _root_.aux_sym_4249.AuxNs4096.auxDef_820 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem aux_lem_23964 (p D : ℕ) : AuxNs3632 (auxDef_820 p D) := .aux_lem_555 (measurable_id.mul_const _).floor
theorem aux_lem_26846 (p D : ℕ) (s t : Kˣ) : (n.aux_sym_262 fun a => ((s * t : Kˣ) : K) ^ auxDef_820 p D a) =
    (n.aux_sym_262 fun a => (s : K) ^ auxDef_820 p D a) * n.aux_sym_262 fun a => (t : K) ^ auxDef_820 p D a := by
  rw [aux_sym_262, aux_sym_262, aux_sym_262, ← aux_eq_lem_7004 ((aux_lem_23964 p D).map ((s : K) ^ ·)) ((aux_lem_23964 p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem aux_eq_lem_7654 (p D : ℕ) : (n.aux_sym_262 fun a => ((1 : Kˣ) : K) ^ auxDef_820 p D a) = 1 :=
  (congrArg n.aux_sym_262 (funext fun _ => one_zpow _)).trans aux_eq_lem_3111
def tor (p D : ℕ) : Kˣ →* (aux_sym_340 M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.aux_sym_262 fun a => (t : K) ^ auxDef_820 p D a
    map_one' := n.aux_eq_lem_7654 p D
    map_mul' := n.aux_lem_26846 p D }
theorem aux_eq_lem_13575 (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.aux_sym_262 fun a => (t : K) ^ auxDef_820 p D a := rfl
def aux_sym_297 (p D : ℕ) (i : ℤ) : aux_sym_340 M := n.aux_sym_262 ({a | auxDef_820 p D a = i}.indicator 1)
private theorem aux_eq_lem_7800 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    auxDef_820 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, auxDef_820, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem aux_eq_lem_16413 (p D : ℕ) (i : ℤ) : aux_decl_375 (n.aux_sym_297 p D i) = n.aux_decl_89.cell (auxDef_820 p D ⁻¹' {i}) :=
  indicator_eq_of_measurable_lem_2 ((aux_lem_23964 p D).aux_sym_8596 i)
private theorem aux_lem_22737 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * aux_sym_3844.aux_sym_6360 (aux_decl_375 (n.aux_sym_297 p D i)) := by
  refine (n.up.aux_lem_28015 (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : auxDef_820 p D ⁻¹' {i} = auxDef_820 p D ⁻¹' Set.Ici i \ auxDef_820 p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have aux_sym_8596 := (aux_lem_23964 p D).aux_lem_309
  rw [aux_eq_lem_16413, ← aux_sym_3844.aux_eq_lem_4150, n.aux_decl_89.measurable_fld_7 _ (aux_sym_8596 _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (aux_sym_8596 _),
    ← n.aux_decl_89.measurable_fld_7 _ (aux_sym_8596 _), ← n.aux_decl_89.measurable_fld_7 _ (aux_sym_8596 _), aux_eq_lem_7800 hp, aux_eq_lem_7800 hp,
    aux_eq_lem_11116, aux_eq_lem_11116, div_eq_mul_inv, div_eq_mul_inv]
theorem aux_lem_31239 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : AuxStruct56 M, (∀ i, G.π i = n.aux_sym_297 p D i) ∧
    (∀ φ : ℤ → K, G.aux_sym_262 φ = n.aux_sym_262 fun a => φ (auxDef_820 p D a)) ∧ (∀ i : ℤ, G.aux_decl_218 i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.aux_sym_117 i = ⨆ b > -(i / (p : ℝ) ^ D), n.aux_sym_9054.step b := by
  have simp := aux_lem_23964 p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, aux_decl_375 (n.aux_sym_297 p D l) = n.aux_decl_89.cell (auxDef_820 p D ⁻¹' T) := fun T => by
    simp only [aux_eq_lem_16413]
    exact (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem n.aux_decl_89 simp.aux_sym_8596 simp.aux_sym_4293 T).symm
  let G : AuxStruct56 M :=
    { π := n.aux_sym_297 p D
      idem i := indicator_eq_of_measurable_lem_7 (simp.aux_sym_8596 i)
      aux_sym_8686 i j hij := aux_iff_lem_715.1 <| (congrArg aux_decl_375 (indicator_eq_of_measurable_lem (simp.aux_sym_8596 i) (simp.aux_sym_8596 j))).trans <| by
        rw [indicator_eq_of_measurable_lem_2 ((simp.aux_sym_8596 i).inter (simp.aux_sym_8596 j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.aux_decl_89.aux_eq_lem_8136]
      total := (iSup_congr (n.aux_eq_lem_16413 p D)).trans (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem_2 n.aux_decl_89 simp.aux_sym_8596 simp.aux_sym_4293)
      sq := n.aux_lem_22737 hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.aux_eq_lem_1357 fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.aux_eq_lem_16435]
    exact (indicator_eq_of_measurable_lem_5 (simp.map φ) (simp.aux_sym_8596 i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [aux_eq_lem_7800 hp, aux_eq_lem_11116])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, aux_eq_lem_7800 hp, Set.compl_Ici, MeasurableMeasureNs6.i_sup_eq_lem_36]
    simp only [aux_eq_lem_12727]
theorem aux_eq_lem_6581 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (algHomDef_149 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.aux_eq_lem_3593 h _)
end AuxNs5727

structure AuxNs3779 (C : AuxNs3234 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  aux_sym_8596 : Measurable h
  mem : MemLp h 2 C.ν
def auxDef_1654 {C : AuxNs3234 X (M.Sub Unit)} {h : X → ℝ} (hh : AuxNs3779 C h) : AuxNs5727 M :=
  ⟨C.aux_sym_5807 (hh.mem.toLp h), C.aux_sym_5807 (-hh.mem.toLp h), C.aux_lem_32421 _⟩
section
variable {C : AuxNs3234 X (M.Sub Unit)} {h : X → ℝ} (hh : AuxNs3779 C h)
private theorem aux_le_lem_2226 (a : ℝ) : (auxDef_1654 hh).up.step a = C.cell {x | a ≤ h x} :=
  C.aux_le_lem_9408 _ hh.aux_sym_8596 hh.mem.coeFn_toLp a
private theorem aux_le_lem_4114 (a : ℝ) : (auxDef_1654 hh).aux_sym_9054.step a = C.cell {x | a ≤ -h x} :=
  C.aux_le_lem_9408 _ hh.aux_sym_8596.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem aux_eq_lem_11322 {f : ℝ → K} (hf : AuxNs3632 f) : (auxDef_1654 hh).aux_sym_262 f = auxDef_8324 C (f ∘ h) :=
  eq_of_measurable_lem_11 hh.aux_sym_8596 (fun _ => (auxDef_1654 hh).eq_of_measurable_lem_25 (C := C.aux_sym_254 h hh.aux_sym_8596) (fun a => (aux_le_lem_2226 hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (aux_le_lem_4114 hh (-a)).symm) hf
theorem aux_eq_lem_10715 {n : AuxNs5727 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.aux_sym_9054.step a) : auxDef_1654 hh = n :=
  AuxNs5727.ext (aux_sym_6440.ext (funext fun a => (aux_le_lem_2226 hh a).trans (h₁ a)))
    (aux_sym_6440.ext (funext fun a => (aux_le_lem_4114 hh a).trans (h₂ a)))
end

end aux_sym_4249.AuxNs4096
