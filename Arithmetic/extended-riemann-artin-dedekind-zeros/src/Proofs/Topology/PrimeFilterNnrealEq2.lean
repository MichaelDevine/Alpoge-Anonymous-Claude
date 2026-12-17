module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Submodule.SubmoduleZmodPrime5

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1029
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem aux_eq_lem_9784 (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k) = S.G (aux_sym_9676 U) (m + 1) k (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 _ k), S.aux_eq_lem_15536 ok.pf aux_lem_29658 hk]

theorem aux_lem_31231 (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) := by
  rw [aux_eq_lem_9784 S ok ι i hk]
  exact ((S.aux_sym_10068 ok.pf hk).eqv.aux_sym_35 aux_lem_19671).aux_sym_7447 (of_finset_lem_47 (Finset.mem_singleton_self _))

end AuxNs1029

theorem aux_lem_31062 : AuxNs1029 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨AuxNs1029.aux_lem_31231 S ok ι i hk, ?_⟩
  rw [aux_sym_251, ← aux_eq_lem_2083]
  exact AuxNs1029.aux_lem_31231 S ok ι i le_rfl

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
