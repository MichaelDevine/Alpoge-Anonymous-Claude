module

public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Metric.DistNnreal5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

structure aux_sym_7899 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ) : Prop where
  aux_sym_7415 : AuxNs1240 c sc g
  fld_935 : 100 ≤ z
  aux_sym_7790 : z ≤ S
  fld_767 : S ^ c ≤ sc.T
  aux_sym_9024 : (sc.n : ℝ) ≤ z
  log_fld_46 : sc.n * Real.log sc.Y ≤ z
  aux_sym_8480 : (g.K : ℝ) ≤ S
  aux_sym_4968 : Real.exp (g.K * g.η) ≤ 2
  fld_1681 : g.η ≤ (z ^ 3)⁻¹
  fld_2759 : (g.β * sc.T) ^ c ≤ sc.G

def integralNnrealFinsetDef_5 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def expDef_80 (sc : AuxStruct286) (g : aux_sym_6503) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.aux_sym_9833.AuxNs38.expFinsetSumDef_2 {g : aux_sym_6503} (s : AuxNs38 g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  aux_sym_3267 : S ^ 20 ≤ N
  aux_sym_9794 : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.AuxNs4445 (a α)
  aux_sym_1787 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  log_fld_15 : ∀ α, Real.log (q α) ≤ z
  fld_1795 : ∀ α, Ω α ∣ q α
  fld_1244 : ∀ α, sc.T ^ c * Ω α ≤ q α
  fld_1643 : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def finsetProdDef_17 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : AuxNs1686)

def _root_.aux_sym_9833.AuxNs1686.auxDef_10495 (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).aux_sym_344 z)

variable {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.aux_sym_9833.AuxNs1686.zmodNnrealDef_11 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) : w.A.M.F :=
  w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X

def _root_.aux_sym_9833.AuxNs1686.aux_decl_8 (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) : w.A.M.F :=
  aux_sym_4518 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def zmodFinsetDef_18 {σ : Type} [DecidableEq σ] {N : ℕ} {q q' aux_sym_9563 : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)) : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.aux_sym_9833.AuxNs1686.zmodFinsetDef_3 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q aux_sym_9563 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (aux_sym_9563 α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1)) : w.A.M.F :=
  aux_sym_4518 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k))

end aux_sym_10207
