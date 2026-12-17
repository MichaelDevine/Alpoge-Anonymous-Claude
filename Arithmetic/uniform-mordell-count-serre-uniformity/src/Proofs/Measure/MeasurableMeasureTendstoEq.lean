module

public import Proofs.Measure.MeasureIntegrablePoly
public import Proofs.Measure.MeasureFilterEnnrealLe2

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
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurable_lem (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [i_union_eq_lem_4]
  exact .iUnion fun k => hm k

theorem of_measurable_measure_lem_3 (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [aux_sym_7861 L] (C : AuxNs3234 X L)

theorem le_of_measurable_lem_18 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.aux_le_lem_9417 hE hF h.eventuallyLE

theorem i_sup_i_union_eq_of_measurable_lem_2 {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.aux_eq_lem_8136]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.i_sup_i_union_eq_of_measurable_lem_3 fun n => hE (g n)

theorem i_sup_eq_of_measurable_lem (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => le_of_measurable_lem_18 C (hm k) (measurable_lem hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [i_union_eq_lem_4, i_sup_i_union_eq_of_measurable_lem_2 C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem i_sup_eq_of_measurable_lem_2 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.fld_1812] using (i_sup_eq_of_measurable_lem C hm hc Set.univ).symm

theorem tendsto_nhds_of_measurable_lem_3 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have aux_sym_8596 := measurable_lem hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    le_of_measurable_lem_18 C (aux_sym_8596 _) (aux_sym_8596 _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.fld_1812, ← top_le_iff, ← i_sup_eq_of_measurable_lem_2 C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (aux_sym_7861.tendsto_nhds_lem_146 mono).const_sub (C.ν.real Set.univ)
  rw [top, C.measurable_fld_7 _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.measurable_fld_7 _ (aux_sym_8596 _), C.measurable_fld_7 _ (aux_sym_8596 _).compl, measureReal_compl (aux_sym_8596 _)]
end auxDef_5037

theorem of_measurable_i_union_lem_2 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have aux_sym_8596 : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E aux_sym_8596 fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (aux_sym_8596 n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [aux_sym_7861 L]

theorem eq_of_measurable_lem_18 {C C' : AuxNs3234 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  of_measurable_i_union_lem_2 (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.aux_eq_lem_8136, C'.aux_eq_lem_8136])
    (by rw [C.fld_1812, C'.fld_1812])
    (fun E hE h => by rw [C.i_sup_i_union_eq_of_measurable_lem_3 hE, C'.i_sup_i_union_eq_of_measurable_lem_3 hE, iSup_congr h])
    (fun E hE h => by rw [C.i_inf_i_inter_eq_of_measurable_lem hE, C'.i_inf_i_inter_eq_of_measurable_lem hE, iInf_congr h]) hE

theorem i_sup_eq_lem_36 (C : AuxNs3234 ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => le_of_measurable_lem_18 C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.i_sup_i_union_eq_of_measurable_lem_3 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {e φ : M.toAuxStruct26.subalgebraDef_25}

theorem aux_lem_706 {a : K} (ha : a ≠ 0) (φ : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (a • φ) = aux_decl_375 φ :=
  le_antisymm (AuxStruct26.Sub.aux_le_lem_2718 a φ ⊤)
    ((congrArg aux_decl_375 (inv_smul_smul₀ ha φ)).ge.trans (AuxStruct26.Sub.aux_le_lem_2718 a⁻¹ (a • φ) ⊤))

theorem eq_of_i_sup_lem_2 {J : Type} {π : J → M.toAuxStruct26.subalgebraDef_25} (top : ⨆ j, aux_decl_375 (π j) = ⊤) {u v : M.toAuxStruct26.subalgebraDef_25}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← aux_iff_lem_715, aux_decl_375, ← top, aux_sym_3844.i_sup_eq_lem_75]
  exact iSup_eq_bot.2 fun j => by rw [← aux_eq_lem_10447, sub_mul, h, sub_self, aux_iff_lem_715]

theorem le_of_tendsto_nhds_lem_6 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.toAuxStruct26.subalgebraDef_25}
    (lim : Tendsto (fun n => aux_sym_3844.aux_sym_332 (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.linearMapDef_4 (ψ n) ≤ T) : S.linearMapDef_4 φ ≤ T := by
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 (T := fun n => aux_decl_375 (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (AuxStruct26.Sub.aux_le_lem_6401 _ _ S).trans (sup_le_sup (h n) (aux_le_lem_3203 _ S))

theorem aux_lem_28205 (he : e * e = e) (h₁ : Stab φ (aux_decl_375 e)) (h₂ : Stab φ (aux_decl_375 (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (aux_iff_lem_514 he).1 ((aux_eq_lem_10447 φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (aux_iff_lem_514 (IsIdempotentElem.one_sub he)).1 ((aux_eq_lem_10447 φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem aux_lem_10027 (h : Commute e φ) : Stab φ (aux_decl_375 e) := by
  rw [Stab, ← aux_eq_lem_10447, ← h.eq]
  exact aux_le_lem_7329 e φ

theorem of_measurable_lem_20 (C : AuxNs3234 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine of_measurable_i_union_lem_2 (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.aux_eq_lem_8136]
    exact (AuxStruct26.Sub.aux_eq_lem_4588 φ).le
  · rw [C.fld_1812]
    exact le_top
  · rw [C.i_sup_i_union_eq_of_measurable_lem_3 hE, Stab, aux_sym_3844.i_sup_eq_lem_75]
    exact iSup_mono h
  · rw [C.i_inf_i_inter_eq_of_measurable_lem hE]
    exact le_iInf fun n => (AuxStruct26.Sub.aux_le_lem_3456 φ (iInf_le _ n)).trans (h n)

end aux_sym_4249.AuxNs4096.MeasurableMeasureNs6
