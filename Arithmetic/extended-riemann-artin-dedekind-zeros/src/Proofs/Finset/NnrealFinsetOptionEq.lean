module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Finset.NnrealFinsetListMem

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1393
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : Set X}

theorem finset_eq_of_option_lem_2 (h : AuxNs938 K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    aux_sym_4518 Finset.univ u = u none ⊞₂ aux_sym_4518 Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, eq_of_finset_lem_289 h hn (fun i _ => hu i),
    aux_sym_4366.eq_of_finset_lem_98 h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem finset_eq_of_option_lem_3 (h : AuxNs938 K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    aux_sym_4518 Finset.univ u = u none ⊞₂ u (some none) ⊞₂ aux_sym_4518 Finset.univ fun z => u (some (some z)) := by
  rw [finset_eq_of_option_lem_2 h u hu, finset_eq_of_option_lem_2 h (fun a => u (some a)) (fun a => hu _),
    AuxNs938.aux_lem_58 h (hu _) (hu _) (aux_sym_9833.mem_of_finset_lem_69 h _ fun i _ => hu _)]

end aux_sym_10207.AuxNs3964.AuxNs1393

end
