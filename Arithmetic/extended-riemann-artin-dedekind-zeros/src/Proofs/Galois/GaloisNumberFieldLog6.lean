module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def auxDef_5642 (aux_sym_7739 : κ → ι) {q q' : ℕ} (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') :
    κ → aux_sym_1797 → aux_sym_8728 E.w.D q :=
  fun k => E.w.auxDef_6287 1 (X k) fun o => -E.w.algHomDef_175 1 (aux_sym_7894 (aux_sym_7739 k)) o

def auxDef_12045 (aux_sym_7739 : κ → ι) {q q' : ℕ} (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') :
    E.w.W.M.F :=
  aux_sym_9505 E.w.W fun o => fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o

def auxDef_5154 (aux_sym_7739 : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') :
    E.w.W.M.F :=
  aux_sym_9505 E.w.W fun o => ((fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o)), fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o)

def logCardDef_10 (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def finsetDef_364 (aux_sym_7739 : κ → ι) (Θ : ι → aux_sym_4209 L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') : E.w.W.M.F :=
  aux_sym_4518 Finset.univ (fun b => E.A • E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂ s.toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894

def cardDef_121 (aux_sym_6518 : ℕ) (aux_sym_7739 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ AuxNs2909 (fun o => ((fun k => X k o), fun b => aux_sym_7894 b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ aux_sym_6518 ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ aux_sym_6518 ∧
    E.logCardDef_10 κ q ≤ E.Z ^ aux_sym_6518 ∧ E.logCardDef_10 ι q' ≤ E.Z ^ aux_sym_6518 ∧ aux_sym_7570 E.w E.sc m q ∧ aux_sym_7570 E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end aux_sym_10207.AuxNs3964

end
