import Proofs.General.AuxModule57
import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944

open Height Polynomial

inductive aux_sym_170
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : aux_sym_170)
  | mul (a b : aux_sym_170)
  | neg (a : aux_sym_170)
  | inv (a : aux_sym_170)

inductive aux_sym_7387
  | eq (a b : aux_sym_170)
  | base (a : aux_sym_170)
  | int (a : aux_sym_170)
  | not (φ : aux_sym_7387)
  | and (φ ψ : aux_sym_7387)
  | ex (φ : aux_sym_7387)
  | aux_sym_9758 (l : List ℕ) (φ : aux_sym_7387)

def aux_sym_170.aux_sym_293 : aux_sym_170 → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.aux_sym_293 b.aux_sym_293)
  | mul a b => Nat.pair 3 (Nat.pair a.aux_sym_293 b.aux_sym_293)
  | neg a => Nat.pair 4 a.aux_sym_293
  | inv a => Nat.pair 5 a.aux_sym_293

def aux_sym_7387.aux_sym_293 : aux_sym_7387 → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.aux_sym_293 b.aux_sym_293)
  | base a => Nat.pair 1 a.aux_sym_293
  | int a => Nat.pair 2 a.aux_sym_293
  | not φ => Nat.pair 3 φ.aux_sym_293
  | and φ ψ => Nat.pair 4 (Nat.pair φ.aux_sym_293 ψ.aux_sym_293)
  | ex φ => Nat.pair 5 φ.aux_sym_293
  | aux_sym_9758 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.aux_sym_293)

def aux_sym_170.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : aux_sym_170 → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def aux_sym_7387.aux_sym_305 (p : ℕ) [Fact p.Prime] : aux_sym_7387 → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.aux_sym_305 p v
  | and φ ψ, v => φ.aux_sym_305 p v ∧ ψ.aux_sym_305 p v
  | ex φ, v => ∃ x, φ.aux_sym_305 p fun i => Nat.casesOn i x v
  | aux_sym_9758 l φ, v => φ.aux_sym_305 p fun i => v (l.getD i 0)

abbrev AuxNs2209 := ∀ (p : ℕ) [Fact p.Prime], aux_sym_4014 →+* PadicAlgCl p

structure aux_sym_7037 [Primcodable aux_sym_4014] (e : AuxNs2209) : Prop where
  add : Computable₂ fun a b : aux_sym_4014 => a + b
  mul : Computable₂ fun a b : aux_sym_4014 => a * b
  conj : ComputablePred fun x : List aux_sym_4014 × List aux_sym_4014 => ∃ g : RingAut aux_sym_4014, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List aux_sym_4014 × List aux_sym_4014 => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut aux_sym_4014), ringHomPrimeNormDef_7 (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List aux_sym_4014 => ∃ (_ : Fact x.1.1.Prime) (φ : aux_sym_7387),
    φ.aux_sym_293 = x.1.2 ∧ φ.aux_sym_305 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def AuxNs1833 (b : ℕ) : Set aux_sym_4014 :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def AuxNs344 {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → aux_sym_7387, Computable (fun a => (φ a).aux_sym_293) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).aux_sym_305 p v

end AuxNs1944
