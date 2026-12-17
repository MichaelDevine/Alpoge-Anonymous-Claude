module

public import Proofs.Measure.MeasureZmodExp8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open Classical

def aux_sym_165 (r i : ℕ) : aux_sym_2427 := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def auxDef_13334 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : aux_sym_2427 := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then aux_sym_165 r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def expDef_28 (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def expDef_75 (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev AuxNs5398 (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def auxDef_4350 {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : AuxNs5398 n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def aux_sym_5972 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : aux_sym_2427 := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev auxDef_489 (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (AuxNs5398 m r Λ × Fin N₁) × Fin (r + 1)

def auxDef_1510 {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : auxDef_489 m r Λ N₁) : aux_sym_2427 :=
  aux_sym_5972 r (auxDef_4350 f α.1.1) α.2

def logSumDef_5 (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : auxDef_489 m r Λ N₁, aux_sym_2427.wt (auxDef_1510 f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : aux_sym_9833.AuxNs1686)

structure AuxNs5245 (sc : AuxStruct286) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  fld_1735 : ∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)
  fld_497 : ∀ α j k, h_step_51540 α j k ≤ auxDef_13334 r η k₀ α.2 j k
  fld_2099 : ∀ α j k, ¬ expDef_75 η k → h_step_51540 α j k = 0
  fld_1798 : ∀ α j k, expDef_28 η β k → h_step_51540 α j k = aux_sym_165 r α.2 j k
  y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)
  rat : AuxNs243 y R D o
  aux_sym_9458 : aux_sym_1607 y ≤ ν
  abv : aux_sym_7357.AuxNs6750 sc (fun α => (h_step_51540 α).aux_sym_3831 h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), ZmodDistLogStruct2 w sc q₁ ((auxDef_13334 r η k₀ α.2).aux_sym_3831 h η),
    (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) →
      Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : AuxNs462 y S Λ e
  fld_1934 : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end aux_sym_10207.AuxNs259
