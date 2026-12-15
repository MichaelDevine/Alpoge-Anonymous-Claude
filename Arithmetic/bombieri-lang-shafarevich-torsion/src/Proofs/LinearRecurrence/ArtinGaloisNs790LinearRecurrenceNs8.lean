import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790

open Height Polynomial

inductive LinearRecurrenceNs8
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : LinearRecurrenceNs8)
  | mul (a b : LinearRecurrenceNs8)
  | neg (a : LinearRecurrenceNs8)
  | inv (a : LinearRecurrenceNs8)

inductive LinearRecurrenceNs106
  | eq (a b : LinearRecurrenceNs8)
  | base (a : LinearRecurrenceNs8)
  | int (a : LinearRecurrenceNs8)
  | not (φ : LinearRecurrenceNs106)
  | and (φ ψ : LinearRecurrenceNs106)
  | ex (φ : LinearRecurrenceNs106)
  | core_arithmetic_eq_lem_22754 (l : List ℕ) (φ : LinearRecurrenceNs106)

def LinearRecurrenceNs8.tensorLiouvilleDef_16 : LinearRecurrenceNs8 → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.tensorLiouvilleDef_16 b.tensorLiouvilleDef_16)
  | mul a b => Nat.pair 3 (Nat.pair a.tensorLiouvilleDef_16 b.tensorLiouvilleDef_16)
  | neg a => Nat.pair 4 a.tensorLiouvilleDef_16
  | inv a => Nat.pair 5 a.tensorLiouvilleDef_16

def LinearRecurrenceNs106.tensorLiouvilleDef_16 : LinearRecurrenceNs106 → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.tensorLiouvilleDef_16 b.tensorLiouvilleDef_16)
  | base a => Nat.pair 1 a.tensorLiouvilleDef_16
  | int a => Nat.pair 2 a.tensorLiouvilleDef_16
  | not φ => Nat.pair 3 φ.tensorLiouvilleDef_16
  | and φ ψ => Nat.pair 4 (Nat.pair φ.tensorLiouvilleDef_16 ψ.tensorLiouvilleDef_16)
  | ex φ => Nat.pair 5 φ.tensorLiouvilleDef_16
  | core_arithmetic_eq_lem_22754 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.tensorLiouvilleDef_16)

def LinearRecurrenceNs8.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : LinearRecurrenceNs8 → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def LinearRecurrenceNs106.IsSaturated (p : ℕ) [Fact p.Prime] : LinearRecurrenceNs106 → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.IsSaturated p v
  | and φ ψ, v => φ.IsSaturated p v ∧ ψ.IsSaturated p v
  | ex φ, v => ∃ x, φ.IsSaturated p fun i => Nat.casesOn i x v
  | core_arithmetic_eq_lem_22754 l φ, v => φ.IsSaturated p fun i => v (l.getD i 0)

abbrev WittSubspaceNs360 := ∀ (p : ℕ) [Fact p.Prime], AlgebraicNumbers →+* PadicAlgCl p

structure EffectiveForm [Primcodable AlgebraicNumbers] (e : WittSubspaceNs360) : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b
  conj : ComputablePred fun x : List AlgebraicNumbers × List AlgebraicNumbers => ∃ g : RingAut AlgebraicNumbers, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut AlgebraicNumbers), IsNormAbsPrimeLePred (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : LinearRecurrenceNs106),
    φ.tensorLiouvilleDef_16 = x.1.2 ∧ φ.IsSaturated x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def CoreArithmeticNs1004 (b : ℕ) : Set AlgebraicNumbers :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def LinearRecurrenceNs10 {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → LinearRecurrenceNs106, Computable (fun a => (φ a).tensorLiouvilleDef_16) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).IsSaturated p v

end ArtinGaloisNs790
