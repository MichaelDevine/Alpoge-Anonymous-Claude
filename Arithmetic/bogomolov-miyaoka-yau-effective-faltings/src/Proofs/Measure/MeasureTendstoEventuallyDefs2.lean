module

public import Proofs.Measure.MeasureAlgHomZmod
public import Proofs.General.AuxModule39

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

section aux_sym_1065
variable {A : aux_sym_279} (d : AuxNs273 A) (R : AuxNs6363) (lam : ℕ → ℕ)

structure aux_sym_7570 (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.AuxNs1526 (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, aux_sym_10033.AuxNs2652 (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev auxDef_11078 (A : aux_sym_279) := aux_sym_8508 R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def aux_sym_96 (y : ℕ → A.M.F) (x : auxDef_11078 R lam A) : Prop := aux_sym_7570 d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def AuxNs1071 (a : ℝ≥0) : Set (auxDef_11078 R lam A) :=
  {x | ∃ y, aux_sym_96 d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) ⌈(a : ℝ) * lam i⌉₊}
def AuxNs5212 : Set (auxDef_11078 R lam A) := {x | ∃ y, aux_sym_96 d R lam y x} ∩ closure (⋃ a, AuxNs1071 d R lam a)
noncomputable def auxDef_2486 (x : auxDef_11078 R lam A) : ℝ :=
  sInf {r | ∃ y, aux_sym_96 d R lam y x ∧ r = aux_sym_10758 R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def aux_decl_898 (x : auxDef_11078 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, aux_sym_96 d R lam y x ∧ (fun p => dist (A.auxDef_6224 p.2 (y p.1)) (w p)) =o[R.filterComapDef] fun p => (lam p.1 : ℝ)
end aux_sym_1065

structure AuxStruct10 (R : AuxNs6363) where
  A : aux_sym_279
  d : AuxNs273 A
  c₀ : ℝ
  hA : d.aux_decl_646 c₀
  lam : ℕ → ℕ
  aux_sym_9372 : Tendsto lam atTop atTop
  aux_sym_6560 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  aux_sym_1290 : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  fld_2002 : 0 < κ
  aux_sym_4428 : ℕ → ℝ
  aux_sym_10812 : ℕ → ℝ
  tendsto_nhds_fld_2 : Tendsto (fun i => aux_sym_4428 i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  tendsto_nhds_fld : Tendsto (fun i => aux_sym_10812 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (A.res p.2) R.n
  aux_sym_9699 : ∀ᶠ p in R.filterComapDef, ZmodDistNnrealStruct (ζ p) (aux_sym_4428 p.1) (aux_sym_10812 p.1) (lam p.1)
  aux_sym_3671 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.filterComapDef, aux_sym_2011 (ζ p) (aux_sym_4428 p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.AuxNs2477 z → ∀ j : Fin R.n, ∃ (L : auxDef_6683) (y : ℕ → A.M.F) (E : _), R.AuxNs131 L z ∧ aux_sym_7570 d R lam y ∧
    aux_sym_10758 R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.aux_decl_53 z ∧ R.aux_sym_7357 (fun _ : Unit => L) E ∧
    (fun p => dist (A.auxDef_6224 p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef] fun p => (lam p.1 : ℝ)

end aux_sym_4249.AuxNs1028
