import Proofs.WittVector.WittMvpolyMatrix72
import Proofs.WittVector.WittMvpolyFinrankLt
import Foundations.WittVector.WittMvpolyPoly3
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittMatrixDetDef_4 {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (AuxStruct4 K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => aux_sym_3790 p (fun _ : ι => m + 1) K (y
      b (auxDef_7887 j i)))

def wittMvpolyRingHomDef_8 (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1))) :
    aux_sym_3628 p (Fin N) (MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : AuxStruct4 K (fun _ : ι => m + 1) →+* _) (aux_sym_3790 p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def auxDef_3658 (v : aux_sym_384 fun _ : Fin 2 => m + 1) : aux_sym_384 fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def auxDef_6999 (v : aux_sym_384 fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def auxDef_7581 (a : aux_sym_87 fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (auxDef_6999 m j₁ j₂ p) a

variable (K : Type) [Field K]

def mvpolyAlgHomAevalDef_35 :
    AuxStruct4 K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 K fun _ : Fin
              2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def coeffDef_38 (b : aux_sym_87 fun _ : Fin N => m + 1) (P : AuxStruct4 K fun _ : Fin N => m +
    1) : AuxStruct4 K fun _ : Fin 2 => m + 1 :=
  (mvpolyAlgHomAevalDef_35 m j₁ j₂ K P).coeff b
end Two

def wittMvpolySubmoduleDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : AuxStruct4 K fun _ : Fin N => m + 1) (γ : ℝ) (aux_sym_8611 : Submodule K (AuxStruct4 K
        fun _ : ι => m + 1)),
    Q ∈ submoduleDef_45 p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittRingHomSumDef_2 p K m N y a) Q ∈
        aux_sym_8611) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K σ m N y a) Q).coeff β ∈
    aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (c * γ)

def wittPrimeFinsetDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aux_sym_3790 p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (wittMatrixDetDef_4 p K m y j)) ∧
    (∀ j, aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j) = ((wittMatrixDetDef_4 p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (AuxStruct4 K fun _ : ι => m + 1),
      (∀ b, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b i) = if i = j then wittMatrixDetDef_4 p K
          m y j₁ else 0) ∧
      (∑ b, c b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittMatrixDetDef_4 p K m y j).coeff 0

def wittMvpolyPrimeDef_57 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : AuxStruct4 K fun _ : Fin N => m + 1) (b : aux_sym_87 fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, auxDef_7581 m j₁ j₂ p b ≤ auxDef_7581 m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : aux_sym_384 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : aux_sym_87 fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * auxDef_7581 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (coeffDef_38 m j₁ j₂ K b P))


def primeDef_132 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : AuxStruct4 K fun _ : Fin N => m + 1,
    (∀ (b : aux_sym_87 fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ submoduleDef_85 p (fun _ : Fin N => m + 1) K 1 γ →
      coeffDef_38 m j₁ j₂ K b P ∈
        submoduleDef_85 p (fun _ : Fin 2 => m + 1) K 1 (γ - (auxDef_7581 m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                1))) ∧
    (P ≠ 0 → ∃ b : aux_sym_87 fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, auxDef_7581 m j₁ j₂ p b ≤ auxDef_7581 m j₁ j₂ p
          a) ∧ coeffDef_38 m j₁ j₂ K b P ≠ 0)

end aux_sym_4781.AuxNs4098
