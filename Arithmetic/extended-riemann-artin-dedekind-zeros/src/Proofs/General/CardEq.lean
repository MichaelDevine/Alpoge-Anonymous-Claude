module

public import Proofs.ZMod.ZmodDefs2
public import Proofs.ZMod.ZmodLt
public import Proofs.ZMod.ZmodFinsetCard15
public import Proofs.Measure.MeasureZmodFinsetEq
public import Proofs.ZMod.ZmodFinsetCard17
public import Proofs.ZMod.ZmodEq3
public import Proofs.ZMod.RingHomZmod

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

namespace AuxNs6424

variable (S : AuxNs6424)

theorem aux_eq_lem_5057 (j : ℕ) : S.N j = S.P * S.aux_sym_11007 j :=
  AuxNs362.aux_eq_lem_5057 S j

theorem aux_sym_8414 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  AuxNs362.aux_sym_8414 S j hj

theorem aux_sym_4848 : S.N 0 = S.Ω * S.aux_sym_2654 :=
  AuxNs362.aux_sym_4848 S

end AuxNs6424

variable {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs4832

variable {S : AuxNs6424} (L : AuxNs4832 S D)

theorem aux_eq_lem_2650 (j : ℕ) (a T : ℤ) : aux_sym_102 S.P j a T % S.P = T % S.P :=
  AuxNs362.aux_eq_lem_2650 S j a T

theorem aux_eq_lem_4868 (j : ℕ) (a T : ℤ) : (a + aux_sym_6061 j * aux_sym_102 S.P j a T) / S.P = a / S.P :=
  AuxNs362.aux_eq_lem_4868 S j a T

theorem aux_lt_lem_1113 (j : ℕ) (a T : ℤ) : |aux_sym_102 S.P j a T| < S.P :=
  AuxNs362.aux_lt_lem_1113 S j a T

theorem aux_le_lem_9218 (j : ℕ) (ω : aux_sym_1797) (c : D) : |L.T j ω c| ≤ S.Ω :=
  AuxNs362.aux_le_lem_9218 L j ω c

theorem aux_lem_18355 (j : ℕ) (hj : j ≤ S.r) :
    AuxNs2909 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.aux_lem_18355 L j hj

theorem aux_eq_lem_15275 (j : ℕ) (ω : aux_sym_1797) : zmodDef_91 S.P (L.X' j ω) = L.δ j ω :=
  AuxNs362.aux_eq_lem_15275 L j ω

theorem card_le_lem_55 (j : ℕ) (hj : j < S.r) :
    aux_sym_297 (fun ω => aux_decl_1007 S.P (S.aux_sym_11007 j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.card_le_lem_55 L j hj

theorem aux_lem_31658 : auxDef_10189 (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  AuxNs362.aux_lem_31658 L

theorem aux_lem_28870 : AuxNs2909 fun ω (j : Fin S.r) => L.H j ω :=
  ZmodFinsetNs4.aux_lem_28870 L

theorem aux_exists_lem_426 : ∃ (m : ℕ) (C : aux_sym_1797 → Fin m),
    AuxNs2909 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ auxDef_10189 C (fun ω => (L.V ω, L.A ω)) ∧
      auxDef_10189 (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  ZmodFinsetNs4.aux_exists_lem_426 L

theorem aux_lem_10669 (j : ℕ) (hj : j < S.r) :
    auxDef_10189 (fun ω => (L.aux_sym_81 (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  AuxNs413.aux_lem_10669 L j hj

theorem aux_lem_6080 (j : ℕ) (hj : j < S.r) :
    auxDef_10189 (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.aux_sym_81 (j + 1) ω, L.V ω, L.A ω)) :=
  AuxNs413.aux_lem_6080 L j hj

theorem aux_lem_18522 : AuxNs2909 fun ω => (L.aux_sym_81 S.r ω, L.V ω, L.A ω) :=
  AuxNs451.aux_lem_18522 L

end AuxNs4832

end aux_sym_10207.aux_sym_141.AuxNs5544
