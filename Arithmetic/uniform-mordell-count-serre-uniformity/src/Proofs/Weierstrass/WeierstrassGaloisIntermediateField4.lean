module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

open aux_sym_4157 Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev auxDef_4741 (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def weierstrassComplexDef_3 (Λ : PeriodPair) : auxDef_4741 p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (aux_sym_8280 Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (aux_sym_8280 Λ h a)

def zmodDef_179 (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → auxDef_4741 p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def mvpolyMatrixZmodDef_3 (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (auxDef_4741 p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (zmodDef_179 ![1, 0] (m 0)) (Q r) * rename (zmodDef_179 ![0, 1] (m 1)) (Q (k - r))

def matrixZmodDef_7 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : auxDef_4741 p → auxDef_4741 p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def aux_decl_250 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def AuxNs6061 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    aux_sym_8280 Λ ![1, 0] a ∉ Λ.lattice ∧ aux_sym_8280 Λ ![0, 1] a ∉ Λ.lattice

def weierstrassMatrixZmodDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → matrixZmodComplexDef_19 Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (aux_sym_8280 Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (aux_sym_8280 Λ ![0, 1] (m 1))

def auxDef_9495 : Prop := AuxNs6061 → weierstrassMatrixZmodDef_2

def weierstrassMvpolyMatrixDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    matrixZmodComplexDef_19 Λ (∑ i, (b i : ℂ) • fun m => weierstrassZmodComplexDef_3 Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (weierstrassComplexDef_3 Λ) (mvpolyMatrixZmodDef_3 Q S b a k)

def auxDef_4175 : Prop := AuxNs6061 → weierstrassMatrixZmodDef_2 → weierstrassMvpolyMatrixDef

def aux_decl_949 : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), aux_decl_250 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, aux_decl_250 (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, aux_decl_250 (P * Q) ≤ aux_decl_250 P * aux_decl_250 Q) ∧
    (∀ P : MvPolynomial σ ℤ, aux_decl_250 (rename f P) ≤ aux_decl_250 P) ∧
    (∀ c : ℤ, aux_decl_250 (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, aux_decl_250 (X i : MvPolynomial σ ℤ) = 1

def mvpolyMatrixZmodDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ aux_decl_250 (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (mvpolyMatrixZmodDef_3 Q S b a k).totalDegree ≤ T + 3 ∧
        aux_decl_250 (mvpolyMatrixZmodDef_3 Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def auxDef_2311 : Prop := aux_decl_949 → mvpolyMatrixZmodDef_5

def AuxNs5839 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (matrixZmodDef_7 g) (mvpolyMatrixZmodDef_3 Q S b a k) = mvpolyMatrixZmodDef_3 Q S b a k

def galoisIntermediateFieldDef_2 : Prop :=
  ∀ (L : IntermediateField ℚ aux_sym_335) (x : aux_sym_335), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def intermediateFieldMvpolyMatrixDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    weierstrassGaloisIntermediateFieldDef_12 L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : aux_sym_335) : ℂ) = aeval (weierstrassComplexDef_3 Λ) (mvpolyMatrixZmodDef_3 Q S b a k)

def AuxNs5408 : Prop := galoisIntermediateFieldDef_2 → AuxNs5839 → intermediateFieldMvpolyMatrixDef_2

def AuxNs2472 : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + aux_sym_226 d h p / 10 * (T + 3) ≤ aux_sym_226 d h p ^ 2 * T / 10

def AuxNs2058 : Prop :=
  AuxNs5411 → weierstrassIntermediateFieldNumberFieldDef_3 → weierstrassMvpolyMatrixDef → mvpolyMatrixZmodDef_5 → intermediateFieldMvpolyMatrixDef_2 →
    AuxNs2472 → intermediateFieldNumberFieldMatrixDef_6

end AuxNs3019.AuxNs6114.AuxNs3397
