import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.IntermediateField.IntermediateFieldAlgHom5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set
open AuxNs5946 (aux_sym_7787)
def auxDef_4243 : Prop := auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => AuxNs360 k K → aux_sym_311 F j → ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (z : σ → K) D (x : ι → K) m c g, AuxNs15 k K →
  AuxStruct153 (k := F) (j ∘ z) D → AuxStruct77 D m (fun O => ht (j ∘ x) O ^ c) g → g ∈ span F (range j)
def auxDef_7142 : Prop := auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => AuxNs15 k K → AuxNs15 k F → AuxNs360 k K → aux_sym_311 F j → ∀ (τ σ : Type) [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
  (h_step_47882 : ValuationSubring F) (u : τ → F) i (z : σ → K), aux_sym_2744 k h_step_47882 u i → AuxNs2909 h_step_47882 (u i) → IsTranscendenceBasis k z → ∃ O : ValuationSubring L, O.comap (algebraMap F L) = h_step_47882 ∧
    aux_sym_2744 k O (Sum.elim (algebraMap F L ∘ u) (j ∘ z)) (.inl i) ∧ AuxNs2909 O (algebraMap F L (u i)) ∧
    ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = aux_sym_9734 O (algebraMap F L ∘ a)
def intermediateFieldDef_40 : Prop := auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs15 k F → AuxNs360 k F → AuxNs15 k K → AuxNs360 k K → aux_sym_311 F j →
  ∀ W : IntermediateField F L, auxDef_13048 F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def auxDef_8592 : Prop := auxDef_12162 → auxDef_14280 → cardDef_144 → auxDef_3761 → auxDef_5391 → auxDef_12860 → auxDef_5734 → auxDef_4243 → auxDef_7142 → aux_sym_5368 → intermediateFieldDef_40
def auxDef_12274 : Prop := auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → AuxNs15 k K → aux_sym_311 F j → ∀ W : IntermediateField F L, auxDef_13048 F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def auxDef_14167 : Prop := auxDef_5391 → AuxNs5791 → intermediateFieldDef_40 → auxDef_12274
def auxDef_7238 : Prop := auxDef_959 fun k K _ _ _ => IsAlgClosed k → AuxNs15 k K → ∃ V : Submodule k K, V.FG ∧ ∀ W : IntermediateField k K, auxDef_13048 k W →
  ∃ E ≤ V, W = adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}
def auxDef_1302 : Prop := auxDef_12162 → auxDef_5734 → AuxStruct27.aux_sym_388 → auxDef_7238
def auxDef_10288 : Prop := auxDef_6731 → auxDef_5391 → algHomDef_39 → auxDef_7238 → auxDef_12274 → auxDef_13971
def algHomDef_61 : Prop := auxDef_959 fun k W _ _ _ => IsAlgClosed k → auxDef_13048 k W → Finite (W ≃ₐ[k] W)
def auxDef_5314 : Prop := auxDef_12162 → auxDef_6731 → auxDef_5391 → derivationMatrixLinIndepDef → auxDef_13503 → algHomDef_61
def auxDef_2046 : Prop := auxDef_6731 → auxDef_13971 → algHomDef_61 → AuxNs8
theorem aux_lem_20445 (aux_sym_7649 : auxDef_12162) (aux_sym_9242 : auxDef_14280) (aux_sym_9394 : cardDef_144) (rel : auxDef_3761) (sub : auxDef_6731) (aux_sym_4751 : auxDef_5391) (pow : auxDef_12860) (fin : auxDef_5734) (aux_sym_9054 : AuxNs5791) (vec : derivationMatrixLinIndepDef) (aux_sym_1028 : aux_sym_5368) (aux_sym_425 : algHomDef_39) (aux_sym_8551 : auxDef_13503) (b : AuxStruct27.aux_sym_388)
    (den : auxDef_4243) (aux_sym_5818 : auxDef_7142) (aux_sym_6612 : auxDef_8592) (r : auxDef_14167) (aux_sym_7690 : auxDef_1302) (aux_sym_1843 : auxDef_10288) (aux_sym_9166 : auxDef_5314) (map : auxDef_2046) : auxDef_13971 ∧ AuxNs8 :=
  have s := aux_sym_1843 sub aux_sym_4751 aux_sym_425 (aux_sym_7690 aux_sym_7649 fin b) (r aux_sym_4751 aux_sym_9054 (aux_sym_6612 aux_sym_7649 aux_sym_9242 aux_sym_9394 rel aux_sym_4751 pow fin den aux_sym_5818 aux_sym_1028))
  ⟨s, map sub s (aux_sym_9166 aux_sym_7649 sub aux_sym_4751 vec aux_sym_8551)⟩
end aux_sym_9017
