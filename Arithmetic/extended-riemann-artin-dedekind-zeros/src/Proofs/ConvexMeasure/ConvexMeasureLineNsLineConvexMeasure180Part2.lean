module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExistsPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart75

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
  simp

theorem measurable_prop_lem (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [convex_measure_prop_lem_180 f T]
  exact .iUnion fun k => hm k.1

theorem convex_measure_eq_of_measurable_lem_42 (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 X L)

theorem convex_measure_le_of_measurable_lem_56 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.convex_measure_le_of_measurable_lem_48 hE hF h.eventuallyLE

theorem convex_measure_eq_of_measurable_lem_68 {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.measurable_le_lem_26]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.measurable_eq_lem_168 fun n => hE (g n)

theorem convex_measure_mem_of_measurable_lem_2 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => convex_measure_le_of_measurable_lem_56 C (hm k) (measurable_prop_lem hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [convex_measure_prop_lem_180 f T, convex_measure_eq_of_measurable_lem_68 C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem convex_measure_eq_of_measurable_lem_104 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.prop_fld_1436] using (convex_measure_mem_of_measurable_lem_2 C hm hc Set.univ).symm

theorem tendsto_eq_of_measurable_lem_4 (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => measurable_prop_lem hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    convex_measure_le_of_measurable_lem_56 C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((convex_measure_eq_of_measurable_lem_104 C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.measurable_eq_fld_4 _ (hs s).compl, measureReal_compl (hs s), ← C.measurable_eq_fld_4 _ (hs s),
    ← C.measurable_eq_fld_4 _ .univ, C.prop_fld_1436]
end IsMatrixLinearEventuallyPred16

theorem convex_measure_prop_of_measurable_lem_72 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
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
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_of_measurable_lem_126 {C C' : ConvexMeasureNs992 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine convex_measure_prop_of_measurable_lem_72 (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.measurable_le_lem_26, C'.measurable_le_lem_26]) (by rw [C.prop_fld_1436, C'.prop_fld_1436])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.measurable_eq_lem_168 hE, C'.measurable_eq_lem_168 hE]; exact iSup_congr h
  · rw [C.measurable_eq_lem_28 hE, C'.measurable_eq_lem_28 hE]; exact iInf_congr h

theorem convex_measure_eq_lem_3320 (C : ConvexMeasureNs992 ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => convex_measure_le_of_measurable_lem_56 C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.measurable_eq_lem_168 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {e φ : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem convex_measure_eq_lem_158 {a : K} (ha : a ≠ 0) (φ : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (a • φ) = IsSubmoduleAbsExistsPred2 φ := by
  refine le_antisymm (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 a φ (⊤ : M.Sub Unit)) ?_
  have h := CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem convex_measure_eq_lem_4366 {J : Type} {π : J → M.toCoreArithmeticNs170.matrixLinearDef_1282} (top : ⨆ j, IsSubmoduleAbsExistsPred2 (π j) = ⊤)
    {u v : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← convex_measure_iff_lem_114, IsSubmoduleAbsExistsPred2, ← top, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
  simp [← convex_measure_le_lem_2714, sub_mul, h, convex_measure_iff_lem_114]

theorem convex_measure_le_of_tendsto_lem_14 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.toCoreArithmeticNs170.matrixLinearDef_1282} (lim : Tendsto (fun n => ConvexMeasureNs826.artinGaloisDef_56 (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.matrixLinearDef_58 (ψ n) ≤ T) : S.matrixLinearDef_58 φ ≤ T := by
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 (T := fun n => IsSubmoduleAbsExistsPred2 (φ - ψ n)) (by simpa only [convex_measure_eq_lem_6448] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (convex_measure_le_lem_1290 _ _)))

theorem convex_measure_eq_lem_6500 (he : e * e = e) (h₁ : Stab φ (IsSubmoduleAbsExistsPred2 e)) (h₂ : Stab φ (IsSubmoduleAbsExistsPred2 (1 - e))) :
    Commute e φ := by
  have a := (convex_measure_iff_lem_86 he).1 ((convex_measure_le_lem_2714 φ e).trans_le h₁)
  have b := (convex_measure_iff_lem_86 (IsIdempotentElem.one_sub he)).1 ((convex_measure_le_lem_2714 φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem measurable_eq_lem_88 (h : Commute e φ) : Stab φ (IsSubmoduleAbsExistsPred2 e) := by
  show (IsSubmoduleAbsExistsPred2 e).matrixLinearDef_58 φ ≤ IsSubmoduleAbsExistsPred2 e
  rw [← convex_measure_le_lem_2714, ← h.eq]
  exact convex_measure_le_lem_3014 e φ

theorem convex_measure_prop_of_measurable_lem_62 (C : ConvexMeasureNs992 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine convex_measure_prop_of_measurable_lem_72 (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.measurable_le_lem_26]; exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 φ).le)
    (by rw [Stab, C.prop_fld_1436]; exact le_top)
    (fun E hE h => by rw [Stab, C.measurable_eq_lem_168 hE, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.measurable_eq_lem_28 hE]
      exact le_iInf fun n => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ (iInf_le _ n)).trans (h n)) hE

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLineNs
