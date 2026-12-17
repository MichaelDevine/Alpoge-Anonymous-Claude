module

public import Proofs.Measure.MeasureMvpolyPoly3
import Proofs.Polynomial.PolyMatrixDet17

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem AuxNs1909.aux_decl_171 (P : AuxNs1909 p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.aux_sym_127 - (n + 1) * (aux_decl_680 P.c.z P.c.R + ∑ j, ∑ a, aux_decl_680 (P.z j a) P.c.R) -
      p * (aux_decl_620 P.c.z P.c.R + ∑ j, ∑ a, aux_decl_620 (P.z j a) P.c.R) +
      (∑ j, aux_decl_620 (P.aux_sym_477 j) ((p + 1) * P.c.R) + ∑ a, ∑ b, aux_decl_620 (P.aux_sym_5603 a b) ((p + 1) * P.c.R)) ≤
    aux_sym_3844.aux_sym_6360 (P.E n) := by
  let z : AuxNs1156.AuxNs36 p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, AuxNs2652 (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (zmodDef_95 p fun t => z (AuxNs1156.zmodDef_38 (.inl j) t)) = zmodDef_238 P.c.z P.z j := fun j =>
    congrArg (zmodDef_95 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (zmodDef_95 p fun t => z (AuxNs1156.zmodDef_38 (.inr (a, b)) t)) = zmodDef_60 P.z a b := fun a b =>
    congrArg (zmodDef_95 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [AuxNs1156.aux_decl_171 hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end aux_sym_4249.aux_sym_1256
