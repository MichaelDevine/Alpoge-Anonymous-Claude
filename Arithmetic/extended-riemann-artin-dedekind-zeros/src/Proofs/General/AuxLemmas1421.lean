module

public import Proofs.Matrix.MatrixZmodPrime37
public import Proofs.Topology.SubgroupZmodPrimeLe2
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7019 aux_sym_2902 aux_sym_253)

theorem aux_sym_1164 : zmodPrimeDef_20 := by
  intro p _ _ m A _ _ Z aux_sym_5944
  have names : aux_sym_1256.AuxNs2909 fun ω k =>
      aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m) ω :=
    aux_sym_1256.AuxNs1767.aux_lem_1526 (Function.Embedding.refl ℕ) (1 : aux_sym_2902 p m) (aux_sym_6703 A)
  obtain ⟨g, hg⟩ := aux_sym_1256.conj' names.1 aux_sym_5944.1 (aux_sym_1256.aux_sym_1069.aux_lem_22646 names aux_sym_5944)
  have ex : ∃ g : aux_sym_4202, ∀ k, aux_decl_574 g (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold aux_decl_333
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end aux_sym_10207.AuxNs2450.AuxNs4129
