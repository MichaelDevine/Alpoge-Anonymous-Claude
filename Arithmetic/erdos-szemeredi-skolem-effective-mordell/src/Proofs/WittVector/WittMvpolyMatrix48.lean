module
public import Proofs.WittVector.WittMvpolyMatrix42

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def primeDef_68 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittFinsetCoeffDef_3 p (m + 1) (aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K 0) *
    aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K i.succ

def wittRingHomPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => n) (c b) *
        aux_sym_3790 p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ aux_sym_377 p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def primeCoeffDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((primeDef_68 p K m N i).coeff j).support,
      aux_sym_8248 p a 0 = m * p ^ j ∧ aux_sym_8248 p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → aux_sym_8248 p a k.succ = 0

def wittRingHomPrimeDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N → WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((aux_sym_3790 p (fun _ : ι => n) K u - aux_sym_3790 p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => n) (c k) * aux_sym_3790 p (fun _ : ι => n) K (y k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      aux_sym_8248 p a u + aux_sym_8248 p a e = p ^ j ∧ aux_sym_8248 p a u + ∑ k, aux_sym_8248 p a (y k) = p ^ j

def wittPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : AuxStruct4 K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ submoduleDef_85 p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : aux_sym_3628 p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def wittMatrixDetDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (aux_sym_1872 : Matrix (Fin N) (Fin N) (WittVector p K)),
    aux_sym_1872.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : aux_sym_3628 p (Fin N) S)
      (P : AuxStruct4 K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (aux_sym_1872 i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N aux_sym_1872⁻¹) P) = ev K (fun _ : Fin N => m + 1) z P

end aux_sym_5167.AuxNs191.AuxNs380
