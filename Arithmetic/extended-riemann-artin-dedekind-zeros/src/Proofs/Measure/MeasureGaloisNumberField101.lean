module

public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasureGaloisNumberFieldEq85
public import Proofs.Measure.MeasureGaloisNumberFieldLe202
public import Proofs.Measure.MeasureGaloisNumberField189
public import Proofs.Measure.MeasureGaloisNumberField203
public import Proofs.Measure.MeasureGaloisNumberFieldLe67

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs6642

variable {E : AuxNs3964 L} (F : E.AuxNs6642)

open Classical in
def auxDef_11789 : AuxNs2220 L := fun τ' j => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def auxDef_11894 : AuxNs2220 L := aux_sym_7240 F.τ F.i F.f + aux_sym_7240 F.V.1 F.V.2 F.r

theorem aux_eq_lem_15611 : F.s = E.aux_sym_205 F.auxDef_11894 := rfl

def aux_sym_4692 (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance h_step_12629 (i : Option (Fin F.M)) : NeZero (F.aux_sym_4692 i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def aux_sym_1535 : ∀ i : Option (Fin F.M), aux_sym_1797 → aux_sym_8728 E.w.D (F.aux_sym_4692 i)
  | none => F.X
  | some k => F.aux_sym_2741 k

end AuxNs6642

theorem aux_le_lem_6974 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (∀ a ∈ [F.y, F.s, F.aux_sym_5344, F.aux_decl_54, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.AuxNs2627 F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.AuxNs421 F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  AuxNs2255.MeasureGaloisNs200.aux_le_lem_1443

theorem aux_lem_4613 {E : AuxNs3964 L} {m : ℕ} {a : aux_sym_4209 L} (h : aux_sym_4209.aux_sym_7508 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    aux_sym_4209.aux_sym_7508 E.g m (t • a) :=
  AuxNs2255.MeasureGaloisNs200.of_nnreal_lem_219 h ht

theorem aux_lem_6457 {E : AuxNs3964 L} (F : E.AuxNs6642) :
    AuxNs2909 F.X ∧ E.auxDef_4480 F.aux_sym_2741 ∧ (∀ k, AuxNs2909 (E.aux_sym_10502 F.X (F.aux_sym_2741 k))) ∧ E.auxDef_4480 F.aux_sym_1535 :=
  AuxNs2255.MeasureGaloisNs227.aux_lem_21088 F

theorem aux_le_lem_3797 {E : AuxNs3964 L} (F : E.AuxNs6642) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.aux_sym_5344 τ j μ ≤ F.s τ j μ) ∧ F.aux_decl_54 = F.aux_sym_5344 + F.c :=
  AuxNs2255.MeasureGaloisNs37.order F

theorem aux_le_lem_2954 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (∀ τ j μ, F.c τ j μ ≤ E.aux_sym_205 F.auxDef_11789 τ j μ) ∧ E.algHomDef_125 F.auxDef_11894 F.auxDef_11789 ∧
      (∀ V, E.algHomFinsetSumDef_4 F.auxDef_11894 V ≤ 2 * F.r) ∧ (∀ V, E.algHomFinsetSumDef_4 F.auxDef_11789 V ≤ 2 * F.r) ∧
      ((E.aux_sym_134 F.auxDef_11894 + E.aux_sym_134 F.auxDef_11789 : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.auxDef_11894 τ j ≤ F.m) ∧
      ∀ τ j, F.auxDef_11789 τ j ≤ F.m :=
  AuxNs2255.MeasureGaloisNs.aux_decl_356

theorem aux_eq_lem_11342 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, ∀ j, aux_sym_2804 (F.aux_sym_3549 j) = F.aux_decl_458 :=
  AuxNs2255.MeasureGaloisNs227.aux_eq_lem_10890

theorem nnreal_eq_zero_lem_7 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.AuxNs458 (F.aux_sym_4159 w) ∧ (F.aux_sym_4159 w).aux_sym_181 = 0 ∧ aux_sym_2804 (F.aux_sym_4159 w) ≤ E.Z ^ (κ + 1) :=
  AuxNs2255.MeasureGaloisNs171.aux_sym_4323

theorem aux_exists_lem_144 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    E.AuxNs2658 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.AuxNs2658 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  AuxNs2255.MeasureGaloisNs.aux_decl_158 hH

end aux_sym_10207.AuxNs3964

end
