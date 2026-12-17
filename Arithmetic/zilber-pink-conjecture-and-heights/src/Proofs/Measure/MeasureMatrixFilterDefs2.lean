module

public import Proofs.General.AuxModule28
public import Proofs.Measure.MeasureMatrixSubmoduleDefs7
public import Proofs.General.AuxModule7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

variable {N : Type} [AuxClass N] [DecidableEq N]

structure AuxNs6375 (N : Type) [AuxClass N] [DecidableEq N] where
  M : aux_sym_3844.{0} ℚ
  mass : M.aux_sym_127 = 1
  F : aux_sym_1917 N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → aux_sym_1917 N) (a : κ → ℝ)
    (g : Equiv.Perm (auxDef_77 N)), (∀ i, (x i).AuxNs423) → AuxNs4763 g →
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (F ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (F (x i)).step (a i))
  normal : AuxNs1559 aux_sym_1917.AuxNs423 F
  add : ∀ (I I' : Finset N) (x x' : aux_sym_1917 N), x.AuxNs423 → x'.AuxNs423 → x.AuxNs6217 I → x'.AuxNs6217 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : AuxNs2568 aux_sym_1917.AuxNs423 F
  Δ : ℕ → auxDef_6965 N
  aux_sym_1155 : AuxNs6835 aux_sym_1917.AuxNs423 (integralCardDef F) Δ

def AuxNs400.prodDef_67 (m : AuxNs400) : AuxNs6375 auxDef_9505 :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.aux_sym_1155⟩

structure aux_sym_96 (Q : aux_sym_1917 N → Prop) (J : auxDef_6965 N) (M : aux_sym_3844.{0} ℚ) (F : aux_sym_1917 N → M.F) : Prop where
  mass : M.aux_sym_127 = 1
  zero : F aux_sym_1917.aux_sym_256 = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q → integralCardDef F s = J s

def aux_decl_694 {K : Type} [Field K] {M : aux_sym_3844.{u} K} (Q : aux_sym_1917 N → Prop) (F : aux_sym_1917 N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def auxDef_9356 {K : Type} [Field K] {M : aux_sym_3844.{u} K} (Q : aux_sym_1917 N → Prop) (F : aux_sym_1917 N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end aux_sym_4249
