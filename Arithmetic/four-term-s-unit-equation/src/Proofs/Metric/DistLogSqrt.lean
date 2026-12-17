module

public import Proofs.Prime.CoprimeLogNnreal

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

def auxDef_146 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |auxDef_3573 d b - auxDef_3573 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def aux_sym_2654 : Prop := ∀ (L : Type) [aux_sym_7861 L] (y : aux_sym_6440 L) (v : ℝ≥0), 0 < v →
  y.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = auxDef_3573 (Real.sqrt v) c

def aux_sym_7322 : Prop := ∀ (L : Type) [aux_sym_7861 L] (x w : aux_sym_6440 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  aux_decl_247 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def aux_sym_1491 : Prop := ∀ (A : aux_sym_279) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 v → dist (A.auxDef_6224 P y) w ≤ e →
  aux_decl_247 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def aux_sym_2308 : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ aux_decl_429 m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def aux_sym_7491 : Prop := ∀ (A : aux_sym_279) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logSumDef_29 A m φ (w.aux_sym_2728.step a) (w'.aux_sym_2728.step (a - φ)) ≤ ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ *
    dist ((A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w'))

def auxDef : Prop := ∀ (A : aux_sym_279) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logSumDef_29 A m φ (w.aux_sym_2728.step a) (w'.aux_sym_2728.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ aux_decl_429 m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def AuxNs406 : Prop := ∀ (A : aux_sym_279) (y : A.M.F) (a : ℤ) (k : ℕ), A.AuxNs1526 y →
  A.AuxNs1526 (AuxNs6111.auxDef_11272 (a : ℝ) (k : ℝ≥0) y) ∧ A.AuxNs1526 (AuxNs6111.auxDef_11027 (a : ℝ) (k : ℝ≥0) y)

def aux_sym_3200 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), aux_sym_10033.AuxNs2652 y ρ →
  d.D (AuxNs6111.auxDef_11027 (a : ℝ) (k : ℝ≥0) y) + d.D (AuxNs6111.auxDef_11272 (a : ℝ) (k : ℝ≥0) y) = d.D y

def aux_sym_9159 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (AuxNs6111.auxDef_11272 (a : ℝ) (k : ℝ≥0) y)

end aux_sym_5167.E.AuxNs1675

namespace aux_sym_5167.E.AuxNs1675

def auxDef_11158 : Prop := aux_sym_8671 → aux_sym_4170
def aux_decl_723 : Prop := aux_sym_2206 → aux_sym_8671 → aux_sym_4170 → AuxNs358
def auxDef_11971 : Prop := aux_sym_6736 → aux_sym_7689
def auxDef_12420 : Prop := auxDef_146 → aux_sym_2654 → aux_sym_7322
def auxDef_14020 : Prop := aux_sym_7322 → aux_sym_1491
def auxDef_5957 : Prop := aux_sym_2308 → aux_sym_7491 → auxDef

end aux_sym_5167.E.AuxNs1675

