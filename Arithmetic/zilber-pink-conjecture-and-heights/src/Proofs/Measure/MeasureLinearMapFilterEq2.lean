module

public import Proofs.Measure.MeasureMatrixFinrankDefs2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} (G : AuxNs3239 M ι)

theorem aux_eq_lem_11277 (s s' : Set ι) (v : M.toAuxStruct26.W) : (G.aux_sym_297 s).1 ((G.aux_sym_297 s').1 v) = (G.aux_sym_297 (s ∩ s')).1 v := by
  rw [← G.aux_eq_lem_1168]; rfl

theorem aux_lem_378 {s : Set ι} {v : M.toAuxStruct26.W} :
    (fun _ : Unit => v) ∈ (G.aux_sym_60 s).1 ↔ (G.aux_sym_297 s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.aux_sym_297 s).1 (x ()) = v := congrFun hx ()
  rw [aux_eq_lem_11277, Set.inter_self]

theorem aux_mem_lem_2191 (s : Set ι) (v : M.toAuxStruct26.W) : (fun _ : Unit => (G.aux_sym_297 s).1 v) ∈ (G.aux_sym_60 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem aux_sym_6965 : G.aux_sym_297 ∅ = 0 := by
  simp [AuxNs3239.aux_sym_297]

theorem aux_mem_lem_2723 {s : Set ι} {v : M.toAuxStruct26.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.aux_sym_60 s).1 := by
  have h0 : (G.aux_sym_297 sᶜ).1 v = 0 := by
    simp only [AuxNs3239.aux_sym_297, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (aux_lem_378 G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.aux_eq_lem_8747 disjoint_compl_right, Set.union_compl_self, G.aux_eq_lem_8234] :
      G.aux_sym_297 s + G.aux_sym_297 sᶜ = 1)) v

theorem aux_mem_lem_532 {s s' : Set ι} {f : M.toAuxStruct26.subalgebraDef_25}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.toAuxStruct26.W}
    (aux_sym_6589 : (fun _ : Unit => v) ∈ (G.aux_sym_60 s).1) : (fun _ : Unit => f.1 v) ∈ (G.aux_sym_60 s').1 := by
  refine G.aux_le_lem_7720 (fun i hi => ?_) ⟨fun _ => v, aux_sym_6589, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.aux_eq_lem_14439]; exact (aux_lem_378 G (v := x ())).1 hx
  refine aux_mem_lem_2723 G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem sum_eq_of_finset_lem_160 {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.aux_sym_297 {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [AuxNs3239.aux_sym_297, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem aux_eq_zero_lem_2166 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.aux_sym_297 s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
