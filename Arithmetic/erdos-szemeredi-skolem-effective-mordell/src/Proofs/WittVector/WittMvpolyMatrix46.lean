module
public import Proofs.MvPolynomial.MvpolyMatrixDet150
public import Proofs.WittVector.WittMvpolySubmodule34

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def wittFinsetCoeffDef_3 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittFinsetCoeffDef_6 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff 0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def wittPrimeCoeffDef_26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S), ∀ j < n,
    (y * wittFinsetCoeffDef_3 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

def primeCoeffDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) (m n : ℕ) (l : ι), ∀ j ≤ m,
    (wittFinsetCoeffDef_3 p n (aux_sym_3790 p (fun _ : ι => m + 1) K l)).coeff j ∈
      submoduleDef_85 p (fun _ : ι => m + 1) K 1 ((n - 1 : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1))

def wittPrimeCoeffDef_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r → ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p (u.coeff 0) ^ (r - m) * wittFinsetCoeffDef_6 p r m u).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittRingHomSumDef_2 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => m + 1) (a b) * aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)

def aux_sym_7919 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (auxDef_7887 j i)) : MvPolynomial ι K))
end Bin

def aux_decl_681 (m aux_sym_9779 : ℕ) : ℕ := (2 * aux_sym_9779 + 2) ^ 4 ^ m + (m + 1) * aux_sym_9779
def auxDef_2353 (N m aux_sym_9779 : ℕ) : ℕ := 4 * N * (m + 1) * (aux_decl_681 m aux_sym_9779 + aux_sym_9779 + 1)

def wittMvpolySubmoduleDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m aux_sym_9779 : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → aux_decl_681 m aux_sym_9779 < p →
  ∀ (P₀ : AuxStruct4 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ submoduleDef_85 p (fun _ : Fin N => m + 1) K 1 γ → γ ≤ aux_sym_9779 →
  ∀ (aux_sym_8611 : Submodule K (AuxStruct4 K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : aux_sym_87 fun _ : Fin N => m + 1), aux_sym_377 p 1 I ≤ 4 * m →
      ev K (fun _ : Fin N => m + 1) (wittRingHomSumDef_2 p K m N y a) (D p K I P₀) ∈ aux_sym_8611) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ aux_decl_681 m aux_sym_9779 ∧
      aux_sym_2528 p (fun _ : ι => m + 1) K (aeval ![aux_sym_7919 K y j₁, aux_sym_7919 K y j₂] h) ∈
        aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (auxDef_2353 N m aux_sym_9779)

end aux_sym_5167.AuxNs191.AuxNs380
