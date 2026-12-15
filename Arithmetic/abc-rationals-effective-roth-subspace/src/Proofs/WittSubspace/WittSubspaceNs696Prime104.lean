import Proofs.ArtinGalois.WittSubspaceNs696WittMatrix30
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def primeDef_104 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittTeichmullerCoeffDef_2 p (m + 1) (threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K 0) *
    threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K i.succ

def IsWittPrimeSuppLtPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => n) (c b) *
        threeSiteGhzOrWittVar p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ deg_ne_lem p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def IsPrimeSuppCoeffEqZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((primeDef_104 p K m N i).coeff j).support,
      absDef_436 p a 0 = m * p ^ j ∧ absDef_436 p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → absDef_436 p a k.succ = 0

def IsWittPrimeInjNePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N →
      WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((threeSiteGhzOrWittVar p (fun _ : ι => n) K u - threeSiteGhzOrWittVar p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => n) (c k) * threeSiteGhzOrWittVar p (fun _ : ι => n) K (y
            k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      absDef_436 p a u + absDef_436 p a e = p ^ j ∧ absDef_436 p a u + ∑ k, absDef_436 p a (y k) = p ^ j

def IsWittTeichmullerPrimeExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ submoduleAbsDef_16 p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def IsWittMatrixDetNeZeroPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (MatrixLinearNs540 : Matrix (Fin N) (Fin N)
      (WittVector p K)),
    MatrixLinearNs540.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (Fin N) S)
      (P : CoreArithmeticNs16 K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (MatrixLinearNs540 i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N MatrixLinearNs540⁻¹) P) = ev K (fun _ : Fin N => m +
              1) z P

end ExplicitBounds.WittSubspaceNs696
