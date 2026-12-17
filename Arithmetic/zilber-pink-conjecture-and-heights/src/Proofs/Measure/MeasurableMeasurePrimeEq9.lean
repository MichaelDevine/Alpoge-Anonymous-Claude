module

public import Proofs.Measure.MeasurableMeasureSubalgebra
public import Proofs.WittVector.WittZmodPrime4

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_4249.aux_sym_1256

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

namespace AuxStruct92
variable (X : AuxStruct92 p Ω j κ) {E : Set (AuxNs34 B)}

theorem aux_eq_lem_3930 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.measurable_iff_lem_3.2.1 E E hE hE, Set.inter_self]

theorem eq_of_measurable_lem_20 (hE : MeasurableSet E) : aux_decl_375 (X.e E) = X.C.cell E := X.measurable_iff_lem_3.2.2.2.1 E hE

private theorem eq_of_measurable_lem_7 (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.measurable_iff_lem_3.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.measurable_iff_lem_3.1]

theorem eq_of_measurable_lem_2 (hE : MeasurableSet E) : aux_decl_375 (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.eq_of_measurable_lem_7 hE, X.eq_of_measurable_lem_20 hE.compl]

theorem of_measurable_lem_22 (hE : MeasurableSet E) {φ : aux_sym_340 Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  aux_lem_28205 (X.aux_eq_lem_3930 hE) (by rwa [X.eq_of_measurable_lem_20 hE]) (by rwa [X.eq_of_measurable_lem_2 hE])

theorem indicator_eq_of_measurable_lem_6 (hE : MeasurableSet E) : X.e E = auxDef_8324 X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → aux_decl_375 (auxDef_8324 X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (aux_ne_zero_lem_1193 (.aux_decl_155 hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine AuxStruct26.aux_eq_lem_5428 (X.aux_eq_lem_3930 hE) ?_ ((X.eq_of_measurable_lem_20 hE).trans (im E hE).symm) ?_
  · rw [← aux_eq_lem_7004 (.aux_decl_155 hE) (.aux_decl_155 hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : auxDef_8324 X.C (E.indicator 1) + auxDef_8324 X.C (Eᶜ.indicator 1) = 1 := by
      rw [← aux_eq_lem_1786 (.aux_decl_155 hE) (.aux_decl_155 hE.compl), Set.indicator_self_add_compl, aux_eq_lem_3111]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.eq_of_measurable_lem_2 hE).trans (im _ hE.compl).symm

theorem prod_eq_of_measurable_list_lem {σ : Type} {F : σ → Set (AuxNs34 B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.measurable_iff_lem_3.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.measurable_iff_lem_3.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem aux_lem_5635 (β : B) : AuxNs3779 X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem aux_eq_lem_315 {N : B → AuxNs5727 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (aux_sym_9054 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).aux_sym_9054.step a) (D : ℕ) (k : B → ℤ) :
    X.e (aux_sym_5190 (p := p) D k) = finsetProdDef_26 fun β => (N β).aux_sym_297 p D (k β) := by
  have hf : Measurable (auxDef_820 p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : AuxNs34 B | auxDef_820 p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).aux_sym_297 p D (k β) = X.e {ω | auxDef_820 p D (ω β).1 = k β} := fun β => by
    rw [← aux_eq_lem_10715 (X.aux_lem_5635 β) (up β) (aux_sym_9054 β), AuxNs5727.aux_sym_297,
      aux_eq_lem_11322 _ (.aux_decl_155 (measurableSet_eq_fun hf measurable_const)), X.indicator_eq_of_measurable_lem_6 (hF β)]
    rfl
  simp only [finsetProdDef_26, pr, ← X.prod_eq_of_measurable_list_lem hF]
  congr 1
  ext
  simp [aux_sym_5190, auxDef_820]
end AuxStruct92

end aux_sym_4249.AuxNs4096.AuxNs5507
