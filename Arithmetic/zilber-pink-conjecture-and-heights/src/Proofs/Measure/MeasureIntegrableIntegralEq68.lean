module

public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

class AuxStruct53.IsDense {K : Type} [Field K] (W : AuxStruct53 K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.aux_sym_995 W.aux_decl_72 ι = Set.univ
  aux_sym_7269 : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace aux_sym_1256
variable {K : Type} [Field K] (W : AuxStruct53 K) {Γ Δ : Type}

theorem nnreal_eq_lem_4 : ∀ (g : auxDef_4947) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.eq_of_nnreal_lem_290
instance : SMulCommClass auxDef_4947 ℝ≥0 W.M.F := ⟨nnreal_eq_lem_4 W⟩

def aux_sym_9505 (Z : aux_sym_1797 → Γ) : W.M.F := W.F (aux_sym_1917.F (Setoid.ker Z))
def finsetDef_215 (I : Finset aux_sym_247) : W.M.F := W.F (aux_sym_1917.aux_sym_8411 ⊤ I)
def aux_sym_788.top (B : aux_sym_788) : W.M.F := W.F (aux_sym_1917.F B.aux_sym_353)
def aux_sym_788.aux_sym_191 (B : aux_sym_788) : W.M.F := B.g • finsetDef_215 W B.I
def auxDef_12226 (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.aux_sym_995 W.aux_decl_72 Unit
def finsetDef_246 (I : Finset aux_sym_247) : Set (W.M.Sub Unit) :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F I'}
def AuxNs5562 (I : Finset aux_sym_247) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop :=
  S ∈ W.M.aux_sym_995 (finsetDef_246 W I) ι
def AuxNs1285 (I : Finset aux_sym_247) (y : W.M.F) : Prop := ∀ t, AuxNs5562 W I (y.step t)
def aux_sym_788.aux_sym_10349 (B : aux_sym_788) (y : W.M.F) : Prop := AuxNs1285 W B.I (B.g⁻¹ • y)
def AuxNs3858 {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) : Prop :=
  ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.aux_decl_3 ∧
  ∫ t, t ^ (2 * k) ∂x.aux_decl_3 ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * aux_sym_2804 x ^ (2 * k)

end aux_sym_1256
end aux_sym_4249
