module

public import Proofs.Measure.MeasureZmodTendsto6
public import Proofs.Measure.MeasureEventuallyFilterMem
public import Proofs.Measure.MeasureSubgroupCoprimeLe2
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeFilterMem2
public import Proofs.Measure.MeasureEventuallyFilterLe11
public import Proofs.Measure.MeasurableMeasureZmod38
public import Proofs.Measure.MeasureEventuallyFilter35
public import Proofs.Measure.MeasureCoprimeTendstoDefs2
public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Topology.FrequentlyFilterFinset2
public import Proofs.General.AuxModule35

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

def AuxStruct10.aux_sym_5317 {R : AuxNs6363} (S : AuxStruct10 R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.AuxNs408 (aux_sym_2745 c)) :
    AuxNs2914 R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toAuxStruct239 := S.aux_decl_135
    aux_sym_3201 := S.aux_sym_3201 hn
    good := S.aux_decl_173 hn
    fld_1070 := S.aux_sym_9323
    S := S.aux_sym_8373
    aux_sym_2650 := S.dist_le_lem_323
    aux_sym_1616 := S.aux_sym_1616
    aux_sym_10956 := S.aux_sym_10956 a c
    aux_sym_1886 := S.aux_sym_1886
    aux_sym_4441 := S.aux_sym_4441
    aux_sym_8821 := S.aux_sym_8821 hac hc
    aux_sym_2190 := S.aux_sym_2190
    aux_sym_9017 := S.aux_lem_286 h hc
    κ₁ := S.κ₁
    aux_sym_4894 := S.aux_sym_4894 hn }

end aux_sym_4249.AuxNs1028
