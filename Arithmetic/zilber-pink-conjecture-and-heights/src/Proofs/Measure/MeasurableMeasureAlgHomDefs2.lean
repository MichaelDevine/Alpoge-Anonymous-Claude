module

public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureFilterEnnrealLe6
import Proofs.Measure.MeasurableMeasureTendstoEq5
import Proofs.Measure.MeasurableMeasureIntegrable106
import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure AuxNs3632 {β : Type} (f : X → β) : Prop where
  aux_sym_8596 : ∀ k, MeasurableSet (f ⁻¹' {k})
  aux_sym_4293 : (Set.range f).Countable
namespace AuxNs3632
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem aux_lem_309 (hf : AuxNs3632 f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact MeasurableMeasureNs6.measurable_lem hf.aux_sym_8596 hf.aux_sym_4293 T
theorem const (k : β) : AuxNs3632 fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : AuxNs3632 f) {h : Y → X} (hh : Measurable h) : AuxNs3632 (f ∘ h) := by
  exact ⟨fun k => hh (hf.aux_sym_8596 k), hf.aux_sym_4293.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : AuxNs3632 f) (φ : β → γ) : AuxNs3632 fun x => φ (f x) := by
  exact ⟨fun k => hf.aux_lem_309 (φ ⁻¹' {k}), (hf.aux_sym_4293.image φ).mono (Set.range_comp φ f).le⟩
private theorem aux_sym_352 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : AuxNs3632 fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.aux_sym_4293.prod hg.aux_sym_4293).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.aux_sym_8596 _).inter (hg.aux_sym_8596 _)
private theorem aux_lem_439 {g : X → β} (hf : AuxNs3632 f) (h : f = g) : AuxNs3632 g := h ▸ hf
theorem map₂ (hf : AuxNs3632 f) (hg : AuxNs3632 g) (φ : β → γ → δ) : AuxNs3632 fun x => φ (f x) (g x) := by
  exact (hf.aux_sym_352 hg).map fun p => φ p.1 p.2
theorem aux_lem_555 {h : X → ℤ} (hh : Measurable h) : AuxNs3632 h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem aux_decl_155 {E : Set X} (hE : MeasurableSet E) : AuxNs3632 (E.indicator (1 : X → K)) := by
  exact ((aux_lem_555 (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).aux_lem_439
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end AuxNs3632

section Cell
variable (C : AuxNs3234 X (M.Sub Unit))
private theorem aux_lem_21994 {e : Set X → aux_sym_340 M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → aux_decl_375 (e E) = C.cell E) {f : X → K} (hf : AuxNs3632 f) :
    ∃ u : aux_sym_340 M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => aux_sym_3844.aux_sym_332 (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := aux_sym_3844.tendsto_nhds_mem_lem_4 (fun k => k • e (f ⁻¹' {k}))
    ((MeasurableMeasureNs6.of_measurable_measure_lem_3 C.ν hf.aux_sym_8596).of_nonneg_of_le (fun _ => aux_sym_3844.aux_le_lem_4858 _) fun k =>
      (aux_sym_3844.aux_le_lem_1915 (AuxStruct26.Sub.aux_le_lem_2718 k _ ⊤)).trans_eq
        ((congrArg aux_sym_3844.aux_sym_6360 (image _ (hf.aux_sym_8596 k))).trans (C.measurable_fld_7 _ (hf.aux_sym_8596 k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (eq_zero_of_tendsto_eventually_lem_2 hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.aux_sym_8596 k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.aux_sym_8596 j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), aux_iff_lem_715.1 ((image ∅ .empty).trans
          C.aux_eq_lem_8136),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (aux_sym_3844.aux_le_lem_6613 _ _).1.trans (le_of_eq (by rw [← neg_sub, aux_sym_3844.aux_eq_lem_9558]))
theorem aux_ne_zero_lem_1105 : ∃ F : (X → K) → aux_sym_340 M, F 1 = 1 ∧
    (∀ f g, AuxNs3632 f → AuxNs3632 g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, AuxNs3632 f → F (a • f) = a • F f) ∧
    (∀ f, AuxNs3632 f → aux_decl_375 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ AuxNs3632 f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := aux_sym_3844.measurable_iff_lem C
  let F : (X → K) → aux_sym_340 M := fun f => if hf : AuxNs3632 f then (aux_lem_21994 C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : AuxNs3632 q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (aux_lem_21994 C inter image (hq.map φ)).choose_spec.1 _ _ (hq.aux_sym_8596 b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, AuxNs3632 q → ⨆ k, aux_decl_375 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.aux_sym_8596 k)).trans (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem_2 C hq.aux_sym_8596 hq.aux_sym_4293)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (AuxNs3632.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top (hf.aux_sym_352 hg)) fun k => ?_,
        MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top (hf.aux_sym_352 hg)) fun k => ?_⟩,
    fun a f hf => MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.aux_sym_352 hg) fun p => p.1 * p.2, mul_assoc, sp (hf.aux_sym_352 hg) Prod.snd, mul_smul_comm,
      sp (hf.aux_sym_352 hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.aux_sym_352 hg) fun p => p.1 + p.2, add_mul, sp (hf.aux_sym_352 hg) Prod.fst, sp (hf.aux_sym_352 hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.aux_sym_8596 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.aux_sym_8596 k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact aux_iff_lem_715.1 ((image _ .empty).trans C.aux_eq_lem_8136)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := MeasurableMeasureNs6.eq_of_i_sup_lem_2 (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (aux_le_lem_7329 _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      aux_le_lem_7329 _ _))
def auxDef_8324 (f : X → K) : aux_sym_340 M := (aux_ne_zero_lem_1105 C).choose f
variable {C} {f g : X → K}
theorem aux_eq_lem_3111 : auxDef_8324 C 1 = 1 := by
  exact (aux_ne_zero_lem_1105 C).choose_spec.1
theorem aux_eq_lem_7004 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : auxDef_8324 C (f * g) = auxDef_8324 C f * auxDef_8324 C g := by
  exact ((aux_ne_zero_lem_1105 C).choose_spec.2.1 f g hf hg).1
theorem aux_eq_lem_1786 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : auxDef_8324 C (f + g) = auxDef_8324 C f + auxDef_8324 C g := by
  exact ((aux_ne_zero_lem_1105 C).choose_spec.2.1 f g hf hg).2
theorem aux_eq_lem_2854 (a : K) (hf : AuxNs3632 f) : auxDef_8324 C (a • f) = a • auxDef_8324 C f := by
  exact (aux_ne_zero_lem_1105 C).choose_spec.2.2.1 a f hf
theorem aux_ne_zero_lem_1193 (hf : AuxNs3632 f) : aux_decl_375 (auxDef_8324 C f) = C.cell {x | f x ≠ 0} := by
  exact (aux_ne_zero_lem_1105 C).choose_spec.2.2.2.1 f hf
private theorem aux_eq_zero_lem_1103 (hf : ¬ AuxNs3632 f) : auxDef_8324 C f = 0 := by
  exact (aux_ne_zero_lem_1105 C).choose_spec.2.2.2.2 f hf
private theorem aux_eq_lem_5748 {p q : aux_sym_340 M} (hq : q * q = q) (h₁ : aux_decl_375 p = aux_decl_375 q) (h₂ : aux_decl_375 (1 - p) = aux_decl_375 (1
    - q)) :
    p = q := by
  have a := (aux_iff_lem_514 hq).1 h₁.le
  have b := (aux_iff_lem_514 (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem aux_ne_lem_233 (hf : AuxNs3632 f) (hg : AuxNs3632 g) : aux_sym_3844.aux_sym_332 (auxDef_8324 C f - auxDef_8324 C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : AuxNs3632 (f - g) := (hf.map₂ hg (· - ·)).aux_lem_439 rfl
  rw [show auxDef_8324 C f - auxDef_8324 C g = auxDef_8324 C (f - g) by rw [sub_eq_iff_eq_add, ← aux_eq_lem_1786 hfg hg,
                                                                         sub_add_cancel], ← aux_lem_28019,
    aux_ne_zero_lem_1193 hfg, ← aux_sym_3844.aux_eq_lem_4150, C.measurable_fld_7 {x | (f - g) x ≠ 0} (hfg.aux_lem_309 {0}ᶜ)]
  simp [sub_eq_zero]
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
  rw [sub_eq_iff_eq_add, ← aux_eq_lem_1786 (.aux_decl_155 hE.compl) (.aux_decl_155 hE),
      Set.indicator_compl_add_self, aux_eq_lem_3111]
private theorem indicator_eq_of_measurable_lem_2 (hE : MeasurableSet E) : aux_decl_375 (auxDef_8324 C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [aux_ne_zero_lem_1193 (.aux_decl_155 hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem indicator_eq_of_measurable_lem_5 (hf : AuxNs3632 f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    auxDef_8324 C f * auxDef_8324 C (E.indicator 1) = k • auxDef_8324 C (E.indicator 1) := by
  rw [← aux_eq_lem_7004 hf (.aux_decl_155 hE), ← aux_eq_lem_2854 _ (.aux_decl_155 hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem eq_of_indicator_lem {β : Type} {q : X → β} (hq : AuxNs3632 q) {u v : aux_sym_340 M}
    (h : ∀ k, u * auxDef_8324 C ((q ⁻¹' {k}).indicator 1) = v * auxDef_8324 C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact MeasurableMeasureNs6.eq_of_i_sup_lem_2 ((iSup_congr fun k => indicator_eq_of_measurable_lem_2 (hq.aux_sym_8596 k)).trans
    (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem_2 C hq.aux_sym_8596 hq.aux_sym_4293)) h
end h_step_31728

private theorem le_of_indicator_lem (hf : AuxNs3632 f) {S T : M.Sub Unit}
    (h : ∀ k, S.linearMapDef_4 (auxDef_8324 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.linearMapDef_4 (auxDef_8324 C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := aux_lem_21994 C (fun E F hE hF => (indicator_eq_of_measurable_lem hE hF).symm) (fun _ h => indicator_eq_of_measurable_lem_2
      h) hf
  obtain rfl : u = auxDef_8324 C f := eq_of_indicator_lem hf fun k => by
    rw [hu k _ (hf.aux_sym_8596 k) fun _ => id, indicator_eq_of_measurable_lem_5 hf (hf.aux_sym_8596 k) fun _ => id]
  exact MeasurableMeasureNs6.le_of_tendsto_nhds_lem_6 (lim.congr fun s => by rw [← aux_sym_3844.aux_eq_lem_9558, neg_sub]) fun s =>
    AuxStruct26.Sub.sum_le_of_finset_lem_125 fun k _ => (AuxStruct26.Sub.aux_le_lem_2718 k _ S).trans (h k)
private theorem measurable_indicator_iff_lem {S : M.Sub Unit} :
    C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → Stab (auxDef_8324 C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, aux_sym_10934⟩ := aux_sym_3844.measurable_iff_lem C
  rw [aux_sym_10934 S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => AuxStruct26.Sub.linearMapDef_4 φ S ≤ S) (aux_eq_lem_5748
      (indicator_eq_of_measurable_lem_7 hE) ?_ ?_))
  · rw [indicator_eq_of_measurable_lem_2 hE]
    exact image E hE
  · rw [indicator_eq_of_measurable_lem_4 hE, indicator_eq_of_measurable_lem_2 hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem aux_lem_24963 {S : M.Sub Unit} (hS : C.AuxNs6352 S) (f : X → K) : Stab (auxDef_8324 C f) S := by
  by_cases hf : AuxNs3632 f
  · exact le_of_indicator_lem hf fun k => measurable_indicator_iff_lem.1 hS _ (hf.aux_sym_8596 k)
  · exact aux_eq_zero_lem_1103 hf ▸ Stab.aux_sym_256 S
theorem of_measurable_indicator_lem_2 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (auxDef_8324 C (E.indicator 1))
    S) : C.AuxNs6352 S := by
  exact measurable_indicator_iff_lem.2 h
private theorem of_measurable_lem_16 {φ : aux_sym_340 M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (auxDef_8324 C f) φ := by
  by_cases hf : AuxNs3632 f
  · refine eq_of_indicator_lem (C := C) hf fun k => ?_
    have hk := hf.aux_sym_8596 k
    have c : Commute (auxDef_8324 C ((f ⁻¹' {k}).indicator 1)) φ := MeasurableMeasureNs6.aux_lem_28205
        (indicator_eq_of_measurable_lem_7 hk)
      (by rw [indicator_eq_of_measurable_lem_2 hk]; exact h _ hk) (by rw [indicator_eq_of_measurable_lem_4 hk, indicator_eq_of_measurable_lem_2 hk.compl]; exact h _
                                                                       hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, indicator_eq_of_measurable_lem_5 hf hk fun _ => id, mul_assoc φ,
      indicator_eq_of_measurable_lem_5 hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact aux_eq_zero_lem_1103 hf ▸ Commute.zero_left φ
private theorem eq_of_measurable_alg_hom_lem (ψ : aux_sym_340 M →ₐ[K] aux_sym_340 M') {C' : AuxNs3234 Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → aux_decl_375 (ψ (auxDef_8324 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        AuxNs3632 f) :
    ψ (auxDef_8324 C f) = auxDef_8324 C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (auxDef_8324 C (E.indicator 1)) = auxDef_8324 C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    aux_eq_lem_5748 (indicator_eq_of_measurable_lem_7 (hh hE)) (by rw [cell E hE, indicator_eq_of_measurable_lem_2 (hh hE)]) (by
      rw [indicator_eq_of_measurable_lem_4 (hh hE), indicator_eq_of_measurable_lem_2 (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          indicator_eq_of_measurable_lem_4 hE,
        map_sub, map_one])
  refine eq_of_indicator_lem (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.aux_sym_8596 k)]
  rw [← map_mul,
    indicator_eq_of_measurable_lem_5 hf (hf.aux_sym_8596 k) fun _ => id, map_smul, ind _ (hf.aux_sym_8596 k),
    indicator_eq_of_measurable_lem_5 (hf.comp hh) (hh (hf.aux_sym_8596 k)) fun _ => id]
theorem of_measurable_indicator_lem {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (aux_sym_8596 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, AuxNs4561 (auxDef_8324 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : AuxNs4561 (auxDef_8324 C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le aux_sym_8596
  refine fun a => le_of_indicator_lem ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine MeasurableMeasureNs6.le_of_tendsto_nhds_lem_6 (squeeze_zero
    (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [aux_ne_lem_233 (.aux_decl_155 (hle _ (hf' k))) (.aux_decl_155 (aux_sym_8596 _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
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
  obtain ⟨C₀, cell, aux_sym_10934⟩ := comm.aux_lem_32137
  let C := C₀.aux_sym_254 (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.aux_decl_3 :=
    (aux_sym_6440.aux_eq_lem_9475 n.up fun a => by rw [← (cell () a).1]; exact (C.measurable_fld_7 _
                                                    measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact aux_sym_6440.aux_lem_10232 n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => aux_sym_10934 S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.aux_iff_lem_110 S).1 h (mem.toLp _)
  rwa [aux_sym_6440.ext (funext fun a => (C.aux_le_lem_9408 _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    aux_sym_6440.ext (funext fun a => (C.aux_le_lem_9408 _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def aux_decl_89 : AuxNs3234 ℝ (M.Sub Unit) := n.aux_lem_32137.choose
private theorem aux_eq_lem_11116 (a : ℝ) : n.aux_decl_89.cell (Set.Ici a) = n.up.step a := by
  exact (n.aux_lem_32137.choose_spec.2.1 a).1
private theorem aux_eq_lem_12727 (a : ℝ) : n.aux_decl_89.cell (Set.Iic (-a)) = n.aux_sym_9054.step a := by
  exact (n.aux_lem_32137.choose_spec.2.1 a).2
private theorem aux_eq_lem_15331 (a : ℝ) : n.aux_decl_89.cell (Set.Iic a) = n.aux_sym_9054.step (-a) := by
  simpa using n.aux_eq_lem_12727 (-a)
private theorem aux_iff_lem_870 {S : M.Sub Unit} : n.aux_decl_89.AuxNs6352 S ↔ n.AuxNs6352 S := by
  exact n.aux_lem_32137.choose_spec.2.2 S
private theorem eq_of_measurable_lem_25 {C : AuxNs3234 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (aux_sym_9054 : ∀ a, C.cell (Set.Iic a) = n.aux_sym_9054.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
             n.aux_decl_89.cell E = C.cell E := by
  exact MeasurableMeasureNs6.eq_of_measurable_lem_18 (fun a => (n.aux_eq_lem_11116 a).trans (up a).symm)
    (fun a => (n.aux_eq_lem_15331 a).trans (aux_sym_9054 a).symm) hE
def aux_sym_262 (f : ℝ → K) : aux_sym_340 M := auxDef_8324 n.aux_decl_89 f
def AuxNs4985 (φ : aux_sym_340 M) : Prop := ∀ f, Commute (n.aux_sym_262 f) φ
def map {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (n : AuxNs5727 M) : AuxNs5727 M' :=
  ⟨aux_sym_2222 h n.up, aux_sym_2222 h n.aux_sym_9054, aux_sym_3844.aux_lem_8935 _ _ n.aux_sym_2786⟩
theorem aux_eq_lem_3593 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (f : ℝ → K) :
    algHomDef_149 Φ (n.aux_sym_262 f) = (n.map h).aux_sym_262 f := by
  by_cases hf : AuxNs3632 f
  · refine eq_of_measurable_alg_hom_lem (algHomDef_149 Φ) measurable_id (fun E hE => ?_) hf
    rw [aux_decl_375, ← Φ.aux_eq_lem_15408, ← aux_eq_lem_2844, ← aux_decl_375, indicator_eq_of_measurable_lem_2 hE]
    exact ((n.map h).eq_of_measurable_lem_25 (C := n.aux_decl_89.aux_decl_402 (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.aux_eq_lem_11116 a))
      (fun a => congrArg _ (n.aux_eq_lem_15331 a)) hE).symm
  · simp only [aux_sym_262, aux_eq_zero_lem_1103 hf, map_zero]
theorem aux_eq_lem_16496 (f : ℝ → K) : n.aux_sym_191.aux_sym_262 f = n.aux_sym_262 fun a => f (-a) := by
  by_cases hf : AuxNs3632 f
  · exact eq_of_measurable_alg_hom_lem (AlgHom.id K (aux_sym_340 M)) measurable_neg (fun E hE => (indicator_eq_of_measurable_lem_2 hE).trans <|
      n.aux_sym_191.eq_of_measurable_lem_25 (C := n.aux_decl_89.aux_sym_254 _ measurable_neg)
      (fun a => (congrArg n.aux_decl_89.cell (Set.neg_Ici a)).trans (n.aux_eq_lem_12727 a))
      (fun a => (congrArg n.aux_decl_89.cell (Set.neg_Iic a)).trans (n.aux_eq_lem_11116 _)) hE) hf
  · rw [aux_sym_262, aux_sym_262, aux_eq_zero_lem_1103 hf, aux_eq_zero_lem_1103 fun h => hf (by simpa [Function.comp_def] using h.comp
                                                                                                 measurable_neg)]
theorem indicator_eq_lem (a : ℝ) : aux_decl_375 (n.aux_sym_262 ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (indicator_eq_of_measurable_lem_2 measurableSet_Ici).trans (n.aux_eq_lem_11116 a)
theorem indicator_eq_lem_2 (a : ℝ) : aux_decl_375 (n.aux_sym_262 ((Set.Iic (-a)).indicator 1)) = n.aux_sym_9054.step a := by
  exact (indicator_eq_of_measurable_lem_2 measurableSet_Iic).trans (n.aux_eq_lem_12727 a)
variable {n m}
theorem aux_lem_17870 {S : M.Sub Unit} (h : n.AuxNs6352 S) (f : ℝ → K) : Stab (n.aux_sym_262 f) S := by
  exact aux_lem_24963 (n.aux_iff_lem_870.2 h) f
theorem aux_iff_lem_554 {φ : aux_sym_340 M} : n.AuxNs4985 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.aux_sym_9054.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.indicator_eq_lem a ▸ MeasurableMeasureNs6.aux_lem_10027 (h _),
    fun a => n.indicator_eq_lem_2 a ▸ MeasurableMeasureNs6.aux_lem_10027 (h _)⟩, fun h f =>
    of_measurable_lem_16 (fun E hE => MeasurableMeasureNs6.of_measurable_lem_20 n.aux_decl_89 (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.aux_eq_lem_11116 a ▸ h.1 a
  · exact n.aux_eq_lem_15331 a ▸ h.2 _
theorem aux_lem_32259 (h : n.AuxNs5301 m.up) (h' : n.AuxNs5301 m.aux_sym_9054) (f : ℝ → K) : n.AuxNs4985 (m.aux_sym_262 f) := by
  have k := m.aux_sym_2786.aux_lem_32928 n.aux_sym_2786 h h'
  exact aux_iff_lem_554.2 ⟨fun a => aux_lem_17870 (n := m) (k.1 a) f, fun a => aux_lem_17870 (n := m) (k.2 a) f⟩
theorem AuxNs4985.mul {φ ψ : aux_sym_340 M} (h : n.AuxNs4985 φ) (h' : n.AuxNs4985 ψ) : n.AuxNs4985 (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem AuxNs4985.aux_decl_130 {u : (aux_sym_340 M)ˣ} (h : n.AuxNs4985 u.1) : n.AuxNs4985 u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem AuxNs4985.aux_sym_7104 {φ : aux_sym_340 M} (h : n.AuxNs4985 φ) {S : M.Sub Unit} (hS : n.AuxNs6352 S) : n.AuxNs6352
    (S.linearMapDef_4 φ) := by
  refine n.aux_iff_lem_870.1 (of_measurable_indicator_lem_2 fun E hE => ?_)
  rw [Stab, ← AuxStruct26.Sub.aux_eq_lem_2636]
  erw [(h (E.indicator 1)).eq]
  rw [AuxStruct26.Sub.aux_eq_lem_2636]
  exact AuxStruct26.Sub.aux_le_lem_3456 φ (measurable_indicator_iff_lem.1 (n.aux_iff_lem_870.2 hS) E hE)
theorem AuxNs4985.aux_sym_10934 {u : (aux_sym_340 M)ˣ} (h : n.AuxNs4985 u.1) {x : M.F} (hx : n.AuxNs5301 x) : n.AuxNs5301 (auxDef_4375 u •
    x) := by
  exact fun a => h.aux_sym_7104 (hx a)
theorem _root_.aux_sym_4249.AuxNs4096.aux_eq_lem_16080 {u : (aux_sym_340 M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    auxDef_4375 u • x = x := by
  exact aux_sym_6440.ext (funext fun a => by rw [aux_eq_lem_12919, ← aux_eq_lem_7525, aux_eq_lem_9383 h])
variable (n)
def _root_.aux_sym_4249.AuxNs4096.auxDef_820 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem aux_lem_23964 (p D : ℕ) : AuxNs3632 (auxDef_820 p D) := by
  exact .aux_lem_555 (measurable_id.mul_const _).floor
theorem aux_lem_26846 (p D : ℕ) (s t : Kˣ) : (n.aux_sym_262 fun a => ((s * t : Kˣ) : K) ^ auxDef_820 p D a) =
    (n.aux_sym_262 fun a => (s : K) ^ auxDef_820 p D a) * n.aux_sym_262 fun a => (t : K) ^ auxDef_820 p D a := by
  have hs : ∀ u : Kˣ, AuxNs3632 fun a => (u : K) ^ auxDef_820 p D a := fun u => ((aux_lem_23964 p D).map fun i =>
      (u : K) ^ i).aux_lem_439 rfl
  simp only [aux_sym_262, Units.val_mul, mul_zpow]
  exact aux_eq_lem_7004 (hs s) (hs t)
theorem aux_eq_lem_7654 (p D : ℕ) : (n.aux_sym_262 fun a => ((1 : Kˣ) : K) ^ auxDef_820 p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact aux_eq_lem_3111
def tor (p D : ℕ) : Kˣ →* (aux_sym_340 M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.aux_sym_262 fun a => (t : K) ^ auxDef_820 p D a
    map_one' := n.aux_eq_lem_7654 p D
    map_mul' := n.aux_lem_26846 p D }
theorem aux_eq_lem_13575 (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.aux_sym_262 fun a => (t : K) ^ auxDef_820 p D a := rfl
def aux_sym_297 (p D : ℕ) (i : ℤ) : aux_sym_340 M := n.aux_sym_262 ({a | auxDef_820 p D a = i}.indicator 1)
private theorem aux_eq_lem_7800 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    auxDef_820 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, auxDef_820, Int.le_floor, div_le_iff₀ pos]
private theorem aux_eq_lem_16413 (p D : ℕ) (i : ℤ) : aux_decl_375 (n.aux_sym_297 p D i) = n.aux_decl_89.cell (auxDef_820 p D ⁻¹' {i}) := by
  exact indicator_eq_of_measurable_lem_2 ((aux_lem_23964 p D).aux_sym_8596 i)
private theorem aux_lem_22737 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * aux_sym_3844.aux_sym_6360 (aux_decl_375 (n.aux_sym_297 p D i)) := by
  have hs := aux_lem_23964 p D
  refine (aux_sym_6440.aux_lem_28015 n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← aux_sym_3844.aux_eq_lem_4150, aux_eq_lem_16413, show auxDef_820 p D ⁻¹' {i} = auxDef_820 p D ⁻¹' Set.Ici i \ auxDef_820 p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.aux_decl_89.measurable_fld_7 _ ((hs.aux_lem_309 _).diff (hs.aux_lem_309 _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.aux_lem_309 _),
    ← n.aux_decl_89.measurable_fld_7 _ (hs.aux_lem_309 _), ← n.aux_decl_89.measurable_fld_7 _ (hs.aux_lem_309 _), aux_eq_lem_7800 hp,
    aux_eq_lem_7800 hp, n.aux_eq_lem_11116, n.aux_eq_lem_11116, div_eq_mul_inv, div_eq_mul_inv]
theorem aux_lem_31239 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : AuxStruct56 M, (∀ i, G.π i = n.aux_sym_297 p D i) ∧
    (∀ φ : ℤ → K, G.aux_sym_262 φ = n.aux_sym_262 fun a => φ (auxDef_820 p D a)) ∧ (∀ i : ℤ, G.aux_decl_218 i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.aux_sym_117 i = ⨆ b > -(i / (p : ℝ) ^ D), n.aux_sym_9054.step b := by
  have hs := aux_lem_23964 p D
  have sup : ∀ T, ⨆ l ∈ T, aux_decl_375 (n.aux_sym_297 p D l) = n.aux_decl_89.cell (auxDef_820 p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.aux_eq_lem_16413 p D l).trans
      (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem n.aux_decl_89 hs.aux_sym_8596 hs.aux_sym_4293 T).symm
  let G : AuxStruct56 M := ⟨n.aux_sym_297 p D, fun i => indicator_eq_of_measurable_lem_7 (hs.aux_sym_8596 i), fun i j hij =>
    by erw [← aux_iff_lem_715, indicator_eq_of_measurable_lem (hs.aux_sym_8596 i) (hs.aux_sym_8596 j), indicator_eq_of_measurable_lem_2 ((hs.aux_sym_8596 i).inter (hs.aux_sym_8596 j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.aux_decl_89.aux_eq_lem_8136],
    (iSup_congr fun i => n.aux_eq_lem_16413 p D i).trans (MeasurableMeasureNs6.i_sup_eq_of_measurable_lem_2 n.aux_decl_89 hs.aux_sym_8596 hs.aux_sym_4293),
    n.aux_lem_22737 hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.aux_eq_lem_1357 fun i => (G.aux_eq_lem_16435 φ i).trans
    (indicator_eq_of_measurable_lem_5 (hs.map φ) (hs.aux_sym_8596 i) fun a ha => congrArg φ (show auxDef_820 p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [aux_eq_lem_7800 hp, n.aux_eq_lem_11116]
  · rw [← Set.compl_Ici, Set.preimage_compl, aux_eq_lem_7800 hp, Set.compl_Ici]
    exact (MeasurableMeasureNs6.i_sup_eq_lem_36 n.aux_decl_89 _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.aux_eq_lem_12727 b)
theorem aux_eq_lem_6581 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (algHomDef_149 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.aux_eq_lem_3593 h _)
end AuxNs5727

structure AuxNs3779 (C : AuxNs3234 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  aux_sym_8596 : Measurable h
  mem : MemLp h 2 C.ν
def auxDef_1654 {C : AuxNs3234 X (M.Sub Unit)} {h : X → ℝ} (hh : AuxNs3779 C h) : AuxNs5727 M :=
  ⟨C.aux_sym_5807 (hh.mem.toLp h), C.aux_sym_5807 (-hh.mem.toLp h), C.aux_lem_32421 _⟩
section
variable {C : AuxNs3234 X (M.Sub Unit)} {h : X → ℝ} (hh : AuxNs3779 C h)
private theorem aux_le_lem_2226 (a : ℝ) : (auxDef_1654 hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.aux_le_lem_9408 _ hh.aux_sym_8596 hh.mem.coeFn_toLp a
private theorem aux_le_lem_4114 (a : ℝ) : (auxDef_1654 hh).aux_sym_9054.step a = C.cell {x | a ≤ -h x} := by
  exact C.aux_le_lem_9408 _ hh.aux_sym_8596.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem aux_eq_lem_11322 {f : ℝ → K} (hf : AuxNs3632 f) : (auxDef_1654 hh).aux_sym_262 f = auxDef_8324 C (f ∘ h) := by
  refine eq_of_measurable_alg_hom_lem (AlgHom.id K (aux_sym_340 M)) hh.aux_sym_8596 (fun E hE => (indicator_eq_of_measurable_lem_2 hE).trans <| (auxDef_1654 hh).eq_of_measurable_lem_25
    (C := C.aux_sym_254 h hh.aux_sym_8596) (fun a => (aux_le_lem_2226 hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (aux_le_lem_4114 hh (-a)).symm
theorem aux_eq_lem_10715 {n : AuxNs5727 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.aux_sym_9054.step a) : auxDef_1654 hh = n := by
  exact AuxNs5727.ext (aux_sym_6440.ext (funext fun a => (aux_le_lem_2226 hh a).trans (h₁ a)))
    (aux_sym_6440.ext (funext fun a => (aux_le_lem_4114 hh a).trans (h₂ a)))
end

end aux_sym_4249.AuxNs4096
