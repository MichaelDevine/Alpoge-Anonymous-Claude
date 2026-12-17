module

public import Proofs.Measure.MeasureIntegrablePoly4
public import Proofs.Measure.MeasureFilterEnnrealLe6

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.MeasurableMeasureNs6
open aux_sym_4249.aux_sym_1256

section auxDef_5037
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem i_union_eq_lem_4 (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp

theorem measurable_lem (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [i_union_eq_lem_4 f T]
  exact .iUnion fun k => hm k.1

theorem of_measurable_measure_lem_3 (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [aux_sym_7861 L] (C : AuxNs3234 X L)

theorem le_of_measurable_lem_18 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.aux_le_lem_9417 hE hF h.eventuallyLE

theorem i_sup_i_union_eq_of_measurable_lem_2 {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.aux_eq_lem_8136]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.i_sup_i_union_eq_of_measurable_lem_3 fun n => hE (g n)

theorem i_sup_eq_of_measurable_lem (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => le_of_measurable_lem_18 C (hm k) (measurable_lem hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [i_union_eq_lem_4 f T, i_sup_i_union_eq_of_measurable_lem_2 C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem i_sup_eq_of_measurable_lem_2 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.fld_1812] using (i_sup_eq_of_measurable_lem C hm hc Set.univ).symm

theorem tendsto_nhds_of_measurable_lem_3 (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => measurable_lem hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    le_of_measurable_lem_18 C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((i_sup_eq_of_measurable_lem_2 C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (aux_sym_7861.tendsto_nhds_lem_146 mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.measurable_fld_7 _ (hs s).compl, measureReal_compl (hs s), ← C.measurable_fld_7 _ (hs s),
    ← C.measurable_fld_7 _ .univ, C.fld_1812]
end auxDef_5037

theorem of_measurable_i_union_lem_2 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have g := borel_eq_generateFrom_Ici ℝ
  refine (MeasurableSpace.generateFrom_induction _ (fun s _ => P s ∧ P sᶜ) ?_ ?_ ?_ ?_ E
    (g.le E hE)).1
  · rintro _ ⟨a, rfl⟩ -
    obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
    refine ⟨Ici a, ?_⟩
    rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht]
    exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic (u n)
  · exact ⟨empty, by simpa using univ⟩
  · exact fun t _ h => ⟨h.2, by simpa using h.1⟩
  · refine fun s hs h => ⟨iUnion s (fun n => g.ge _ (hs n)) fun n => (h n).1, ?_⟩
    rw [Set.compl_iUnion]
    exact iInter _ (fun n => (g.ge _ (hs n)).compl) fun n => (h n).2

section Line
variable {L : Type*} [aux_sym_7861 L]

theorem eq_of_measurable_lem_18 {C C' : AuxNs3234 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine of_measurable_i_union_lem_2 (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.aux_eq_lem_8136, C'.aux_eq_lem_8136]) (by rw [C.fld_1812, C'.fld_1812])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.i_sup_i_union_eq_of_measurable_lem_3 hE, C'.i_sup_i_union_eq_of_measurable_lem_3 hE]; exact iSup_congr h
  · rw [C.i_inf_i_inter_eq_of_measurable_lem hE, C'.i_inf_i_inter_eq_of_measurable_lem hE]; exact iInf_congr h

theorem i_sup_eq_lem_36 (C : AuxNs3234 ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => le_of_measurable_lem_18 C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.i_sup_i_union_eq_of_measurable_lem_3 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {e φ : M.toAuxStruct26.subalgebraDef_25}

theorem aux_lem_706 {a : K} (ha : a ≠ 0) (φ : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (a • φ) = aux_decl_375 φ := by
  refine le_antisymm (AuxStruct26.Sub.aux_le_lem_2718 a φ (⊤ : M.Sub Unit)) ?_
  have h := AuxStruct26.Sub.aux_le_lem_2718 a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem eq_of_i_sup_lem_2 {J : Type} {π : J → M.toAuxStruct26.subalgebraDef_25} (top : ⨆ j, aux_decl_375 (π j) = ⊤)
    {u v : M.toAuxStruct26.subalgebraDef_25}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← aux_iff_lem_715, aux_decl_375, ← top, aux_sym_3844.i_sup_eq_lem_75]
  simp [← aux_eq_lem_10447, sub_mul, h, aux_iff_lem_715]

theorem le_of_tendsto_nhds_lem_6 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.toAuxStruct26.subalgebraDef_25} (lim : Tendsto (fun n => aux_sym_3844.aux_sym_332 (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.linearMapDef_4 (ψ n) ≤ T) : S.linearMapDef_4 φ ≤ T := by
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 (T := fun n => aux_decl_375 (φ - ψ n)) (by simpa only [aux_lem_28019] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ AuxStruct26.Sub.aux_le_lem_6401 (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (aux_le_lem_3203 _ _)))

theorem aux_lem_28205 (he : e * e = e) (h₁ : Stab φ (aux_decl_375 e)) (h₂ : Stab φ (aux_decl_375 (1 - e))) :
    Commute e φ := by
  have a := (aux_iff_lem_514 he).1 ((aux_eq_lem_10447 φ e).trans_le h₁)
  have b := (aux_iff_lem_514 (IsIdempotentElem.one_sub he)).1 ((aux_eq_lem_10447 φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem aux_lem_10027 (h : Commute e φ) : Stab φ (aux_decl_375 e) := by
  show (aux_decl_375 e).linearMapDef_4 φ ≤ aux_decl_375 e
  rw [← aux_eq_lem_10447, ← h.eq]
  exact aux_le_lem_7329 e φ

theorem of_measurable_lem_20 (C : AuxNs3234 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine of_measurable_i_union_lem_2 (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.aux_eq_lem_8136]; exact (AuxStruct26.Sub.aux_eq_lem_4588 φ).le)
    (by rw [Stab, C.fld_1812]; exact le_top)
    (fun E hE h => by rw [Stab, C.i_sup_i_union_eq_of_measurable_lem_3 hE, aux_sym_3844.i_sup_eq_lem_75]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.i_inf_i_inter_eq_of_measurable_lem hE]
      exact le_iInf fun n => (AuxStruct26.Sub.aux_le_lem_3456 φ (iInf_le _ n)).trans (h n)) hE

end aux_sym_4249.AuxNs4096.MeasurableMeasureNs6
