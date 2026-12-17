module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleLinearMapZmod19

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem eq_of_prime_nnreal_lem_3 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : AuxNs149 p (aux_sym_9676 U) lam) (ι : ℕ ↪ ℕ) (h : aux_sym_4202) {a : aux_sym_7019 p m} (ha : auxDef_11798 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a j) = S.G (aux_sym_9676 U) (m + 1) j (aux_decl_574 h (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a j), S.aux_eq_lem_15536 ok.pf ha hj, (S.aux_sym_10068 ok.pf hj).eqv h _ (aux_lem_10788 ha)]

theorem aux_lem_26962 : primeNnrealDef_8 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj aux_sym_6589
  rw [eq_of_prime_nnreal_lem_3 S ok ι h ha hj, aux_sym_6589]
  exact ((one_smul _ _).symm.trans (eq_of_prime_nnreal_lem_3 S ok ι 1 ha' hj)).symm

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
