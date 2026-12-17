module

public import Proofs.Measure.MeasurableMeasurePrimeLe7
public import Proofs.Measure.MeasureZmodFilter40

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def aux_sym_8043 : ℝ≥0 := Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r)

def nnrealDef_110 (i l : ℕ) : aux_sym_2427 := fun j k =>
  (((aux_sym_637 β r - l : ℕ) : ℝ≥0) * aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k + aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k) /
    (((aux_sym_637 β r - l : ℕ) : ℝ≥0) + 2 * r)

def aux_sym_8570 (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (nnrealDef_110 h η β r k₀ i l).aux_sym_3831 h η

open Classical in
def nnrealDef_33 : ℕ → ℝ → ℝ≥0 :=
  aux_sym_2427.aux_sym_3831 (fun j k => if j < r ∧ auxDef_7234 η k₀ k then 1 else 0) h η

def AuxNs6424 (sc : AuxStruct286) (h_step_38513 US : ℝ) (aux_sym_3342 Q : ℕ) : Prop :=
  (4 : ℝ) ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 ∧ h_step_38513 ≤ Real.log aux_sym_3342 ∧ Real.log aux_sym_3342 ≤ US ∧
    2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def auxDef_13167 (Φ : Type) (Q : ℕ) :
    aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q) ≃ (Φ × Fin (r + 1) → aux_sym_5838.Box fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def auxDef_1987 (sc : AuxStruct286) : ℕ := ⌈aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2⌉₊ + 2

def aux_sym_7739 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {aux_sym_3342 : ℕ} [NeZero aux_sym_3342] (Q : ℕ) [NeZero Q]
    (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    AuxStruct302 w (aux_sym_5838.Box fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) :=
  AuxNs207.aux_sym_5632 aux_injective_lem_52 (0, 1) (aux_sym_8043 h β r) (auxDef_1987 h β r sc) fun v =>
    AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_3342) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def zmodNnrealFinsetDef_2 (w : aux_sym_9833.AuxNs1686) (n i : ℕ) (P : Nat.Primes)
    (E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ •
    aux_sym_312 (P : ℕ) (Finset.univ.image fun v : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)))
      (aux_sym_86.zmodNnrealDef_27 (w := w) P n auxDef_8627 (fun v => some (auxDef_8627 v)) (aux_sym_8043 h β r) (fun _ => (aux_sym_3513 β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => aux_sym_8570 h η β r k₀ i (b.2 : ℕ)) E)
      (aux_sym_86.zmodDef_273 (P : ℕ) (0, 1))

end aux_sym_10207.AuxNs200.AuxNs1422
