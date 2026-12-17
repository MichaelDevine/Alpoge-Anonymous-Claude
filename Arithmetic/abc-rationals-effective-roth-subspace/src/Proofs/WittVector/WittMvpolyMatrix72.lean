import Proofs.MvPolynomial.MvpolyMatrixDet177
import Proofs.WittVector.WittMvpolySubmodule34
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def wittFinsetCoeffDef_3 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittFinsetCoeffDef_6 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def wittPrimeCoeffDef_26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * wittFinsetCoeffDef_3 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittRingHomSumDef_2 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => m + 1) (a b) * aux_sym_3790 p (fun _ : ι => m +
      1) K (y b i)

def aux_sym_7919 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (auxDef_7887 j i)) :
      MvPolynomial ι K))
end Bin

def auxDef_3779 (m aux_sym_9779 : ℕ) : ℕ := (aux_sym_9779 + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * aux_sym_9779
def auxDef_3018 (N m aux_sym_9779 : ℕ) : ℕ := 4 * N * (m + 1) * (auxDef_3779 m aux_sym_9779 + aux_sym_9779 + 1)

def wittMvpolySubmoduleDef_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m aux_sym_9779 : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → auxDef_3779 m aux_sym_9779 < p →
  ∀ (P₀ : AuxStruct4 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ submoduleDef_85 p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ aux_sym_9779 →
  ∀ (aux_sym_8611 : Submodule K (AuxStruct4 K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : aux_sym_87 fun _ : Fin N => m + 1), aux_sym_377 p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (wittRingHomSumDef_2 p K m N y a) (D p K I P₀) ∈ aux_sym_8611) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ auxDef_3779 m aux_sym_9779 ∧
      aux_sym_2528 p (fun _ : ι => m + 1) K (aeval ![aux_sym_7919 K y j₁, aux_sym_7919 K y j₂] h) ∈
        aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (auxDef_3018 N m aux_sym_9779)

end aux_sym_4781.AuxNs4098
