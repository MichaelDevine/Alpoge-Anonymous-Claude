module

public import Proofs.Measure.MeasureMatrixFinrankDefs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} (G : AuxNs3239 M ι)

theorem aux_eq_lem_11277 (s s' : Set ι) (v : M.toAuxStruct26.W) : (G.aux_sym_297 s).1 ((G.aux_sym_297 s').1 v) = (G.aux_sym_297 (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.aux_eq_lem_1168 s s')) v

theorem aux_lem_378 {s : Set ι} {v : M.toAuxStruct26.W} : (fun _ : Unit => v) ∈ (G.aux_sym_60 s).1 ↔ (G.aux_sym_297 s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.aux_sym_297 s).1 (u ()) = v := congrFun e ()
  rw [← e, aux_eq_lem_11277, Set.inter_self]

theorem aux_mem_lem_2191 (s : Set ι) (v : M.toAuxStruct26.W) : (fun _ : Unit => (G.aux_sym_297 s).1 v) ∈ (G.aux_sym_60 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem aux_sym_6965 : G.aux_sym_297 ∅ = 0 := by simp [AuxNs3239.aux_sym_297]

theorem aux_mem_lem_2723 {s : Set ι} {v : M.toAuxStruct26.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.aux_sym_60 s).1 := by
  have split : G.aux_sym_297 s + G.aux_sym_297 sᶜ = 1 := by rw [← G.aux_eq_lem_8747 disjoint_compl_right, Set.union_compl_self, G.aux_eq_lem_8234]
  have off : (G.aux_sym_297 sᶜ).1 v = 0 := by
    rw [AuxNs3239.aux_sym_297, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.aux_sym_297 s).1 v + (G.aux_sym_297 sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← aux_lem_378] at sum

theorem aux_mem_lem_532 {s s' : Set ι} {f : M.toAuxStruct26.subalgebraDef_25} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toAuxStruct26.W} (aux_sym_6589 : (fun _ : Unit => v) ∈ (G.aux_sym_60 s).1) : (fun _ : Unit => f.1 v) ∈ (G.aux_sym_60 s').1 := by
  refine G.aux_le_lem_7720 (f := f) (fun i hi => ?_) ⟨_, aux_sym_6589, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine aux_mem_lem_2723 G (v := f.1 ((G.aux_sym_297 {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.aux_eq_lem_14439]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sum_eq_of_finset_lem_160 {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.aux_sym_297 {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [AuxNs3239.aux_sym_297, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem aux_eq_zero_lem_2166 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.aux_sym_297 s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
