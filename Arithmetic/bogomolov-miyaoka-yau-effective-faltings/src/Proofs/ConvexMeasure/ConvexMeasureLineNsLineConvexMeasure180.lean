module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExists
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart31

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLineNs
open PlacedTensorLiouville.MatrixLinearNs370

section IsMatrixLinearEventuallyPred16
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem convex_measure_prop_lem_180 (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurable_prop_lem (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [convex_measure_prop_lem_180]
  exact .iUnion fun k => hm k

theorem convex_measure_eq_of_measurable_lem_42 (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 X L)

theorem convex_measure_le_of_measurable_lem_56 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.convex_measure_le_of_measurable_lem_48 hE hF h.eventuallyLE

theorem convex_measure_eq_of_measurable_lem_68 {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.measurable_le_lem_26]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.measurable_eq_lem_168 fun n => hE (g n)

theorem convex_measure_mem_of_measurable_lem_2 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => convex_measure_le_of_measurable_lem_56 C (hm k) (measurable_prop_lem hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [convex_measure_prop_lem_180, convex_measure_eq_of_measurable_lem_68 C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem convex_measure_eq_of_measurable_lem_104 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.prop_fld_1436] using (convex_measure_mem_of_measurable_lem_2 C hm hc Set.univ).symm

theorem tendsto_eq_of_measurable_lem_4 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have measurable_exp_eq_of_cont_lem_2 := measurable_prop_lem hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    convex_measure_le_of_measurable_lem_56 C (measurable_exp_eq_of_cont_lem_2 _) (measurable_exp_eq_of_cont_lem_2 _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.prop_fld_1436, ← top_le_iff, ← convex_measure_eq_of_measurable_lem_104 C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono).const_sub (C.ν.real Set.univ)
  rw [top, C.measurable_eq_fld_4 _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 _), C.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 _).compl, measureReal_compl (measurable_exp_eq_of_cont_lem_2 _)]
end IsMatrixLinearEventuallyPred16

theorem convex_measure_prop_of_measurable_lem_72 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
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
      have measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E measurable_exp_eq_of_cont_lem_2 fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (measurable_exp_eq_of_cont_lem_2 n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_of_measurable_lem_126 {C C' : ConvexMeasureNs992 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  convex_measure_prop_of_measurable_lem_72 (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.measurable_le_lem_26, C'.measurable_le_lem_26])
    (by rw [C.prop_fld_1436, C'.prop_fld_1436])
    (fun E hE h => by rw [C.measurable_eq_lem_168 hE, C'.measurable_eq_lem_168 hE, iSup_congr h])
    (fun E hE h => by rw [C.measurable_eq_lem_28 hE, C'.measurable_eq_lem_28 hE, iInf_congr h]) hE

theorem convex_measure_eq_lem_3320 (C : ConvexMeasureNs992 ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => convex_measure_le_of_measurable_lem_56 C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.measurable_eq_lem_168 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {e φ : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem convex_measure_eq_lem_158 {a : K} (ha : a ≠ 0) (φ : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (a • φ) = IsSubmoduleAbsExistsPred2 φ :=
  le_antisymm (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 a φ ⊤)
    ((congrArg IsSubmoduleAbsExistsPred2 (inv_smul_smul₀ ha φ)).ge.trans (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 a⁻¹ (a • φ) ⊤))

theorem convex_measure_eq_lem_4366 {J : Type} {π : J → M.toCoreArithmeticNs170.matrixLinearDef_1282} (top : ⨆ j, IsSubmoduleAbsExistsPred2 (π j) = ⊤) {u v : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← convex_measure_iff_lem_114, IsSubmoduleAbsExistsPred2, ← top, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
  exact iSup_eq_bot.2 fun j => by rw [← convex_measure_le_lem_2714, sub_mul, h, sub_self, convex_measure_iff_lem_114]

theorem convex_measure_le_of_tendsto_lem_14 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (lim : Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.matrixLinearDef_58 (ψ n) ≤ T) : S.matrixLinearDef_58 φ ≤ T := by
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 (T := fun n => IsSubmoduleAbsExistsPred2 (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ S).trans (sup_le_sup (h n) (convex_measure_le_lem_1290 _ S))

theorem convex_measure_eq_lem_6500 (he : e * e = e) (h₁ : Stab φ (IsSubmoduleAbsExistsPred2 e)) (h₂ : Stab φ (IsSubmoduleAbsExistsPred2 (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (convex_measure_iff_lem_86 he).1 ((convex_measure_le_lem_2714 φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (convex_measure_iff_lem_86 (IsIdempotentElem.one_sub he)).1 ((convex_measure_le_lem_2714 φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem measurable_eq_lem_88 (h : Commute e φ) : Stab φ (IsSubmoduleAbsExistsPred2 e) := by
  rw [Stab, ← convex_measure_le_lem_2714, ← h.eq]
  exact convex_measure_le_lem_3014 e φ

theorem convex_measure_prop_of_measurable_lem_62 (C : ConvexMeasureNs992 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine convex_measure_prop_of_measurable_lem_72 (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.measurable_le_lem_26]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 φ).le
  · rw [C.prop_fld_1436]
    exact le_top
  · rw [C.measurable_eq_lem_168 hE, Stab, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
    exact iSup_mono h
  · rw [C.measurable_eq_lem_28 hE]
    exact le_iInf fun n => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ (iInf_le _ n)).trans (h n)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLineNs
