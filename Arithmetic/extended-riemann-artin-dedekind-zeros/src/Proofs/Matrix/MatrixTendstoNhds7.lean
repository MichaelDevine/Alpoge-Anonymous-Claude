module

public import Proofs.Convex.ConvexPolyFilter
public import Proofs.Integration.IntegralFilterLog2
public import Proofs.Measure.MeasureIntegralMatrix4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open aux_sym_10020

abbrev finsetDef_450 (E : Finset ℝ) : Type := Bool ⊕ E

abbrev finsetDef_84 (ρ κ : Type) (I : Finset auxDef_9505) (j : ℕ) : Type := (κ ⊕ ρ) × AuxNs1832 I j

variable {ρ κ : Type}

def aux_sym_3773 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ)
    (ω : aux_sym_8238 I j) :
    finsetDef_450 E → finsetDef_84 ρ κ I j
  | .inl false => (.inl i, ω.aux_sym_5829 ⊥)
  | .inl true => (.inr r, ω.aux_sym_5829 ⊥)
  | .inr e => (.inl i, ω.aux_sym_5829 (s.x i e))

def aux_sym_2084 [Fintype ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ)
    (z : finsetDef_450 E → finsetDef_84 ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : aux_sym_8238 I j, if z = aux_sym_3773 s I E j r i ω then (s.v r i : ℚ) else 0

def finsetDef_206 (E : Finset ℝ) (j : ℕ) (L : ℝ) : finsetDef_450 E → AuxNs119
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * aux_sym_197 j, 0]

def aux_sym_2735 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) :
    finsetDef_450 E → finsetDef_84 ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - integralFinsetDef_2 (s.x i) I j
  | _, _ => 0

def logFinsetCardDef_15 [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ)
    (I : Finset auxDef_9505) (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ *
    (φ.auxDef_2674 (aux_sym_2084 s I E j) (aux_sym_2735 s I E j) - L * (Real.log (Fintype.card ρ) + aux_sym_2064 I j))

def aux_sym_7389 : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def aux_sym_141 (I : Finset auxDef_9505) (E : Finset ℝ) (x : aux_sym_1917 auxDef_9505) : Prop :=
  x.AuxNs423 ∧ x.AuxNs6217 I ∧ AuxNs6574 x E

structure AuxNs3874 (aux_sym_6424 : Flat) where
  M : aux_sym_3844.{0} ℚ
  mass : M.aux_sym_127 = 1
  F : aux_sym_1917 auxDef_9505 → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → aux_sym_1917 auxDef_9505) (a : κ → ℝ)
    (g : Equiv.Perm (auxDef_77 auxDef_9505)), (∀ i, (x i).AuxNs423) → AuxNs4763 g →
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (F ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (F (x i)).step (a i))
  normal : AuxNs1559 aux_sym_1917.AuxNs423 F
  add : ∀ (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505), x.AuxNs423 → x'.AuxNs423 → x.AuxNs6217 I → x'.AuxNs6217 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : AuxNs2568 aux_sym_1917.AuxNs423 F
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ)
      (I : Finset auxDef_9505) (E : Finset ℝ),
    s.AuxNs91 (aux_sym_141 I E) →
    Tendsto (fun p : ℕ × ℕ => logFinsetCardDef_15 (auxDef_11793 aux_sym_6424.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1) aux_sym_7389
      (𝓝 (integralCardDef F s))

end aux_sym_4249.AuxNs65
