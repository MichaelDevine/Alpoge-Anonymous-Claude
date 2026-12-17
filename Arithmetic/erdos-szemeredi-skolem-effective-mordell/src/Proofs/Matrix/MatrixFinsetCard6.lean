module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace87

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

section h_step_43325

variable {K : Type} [Field K] {k r : ℕ}

def auxDef_10911 (γ : Fin k → Kˣ) (n : Fin k → ℤ) : Kˣ := ∏ i, γ i ^ n i

def sumDef_82 (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (n : Fin k → ℤ) : K :=
  ∑ j, a j * (auxDef_10911 (β j) n : K)

def finsetDef_98 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r)) (j₀ : Fin r) (n : Fin k → ℤ) :
    Fin r → K :=
  fun j => if j ∈ I then ((auxDef_10911 (β j) n / auxDef_10911 (β j₀) n : Kˣ) : K) else 1

def auxDef_8814 (f : (Fin k → ℤ) → K) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ), ∀ n, f n = sumDef_82 a β n

end h_step_43325

def auxDef_8822 {k : ℕ} (E : Set (Fin k → ℤ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin k → ℤ) (H : Fin m → AddSubgroup (Fin k → ℤ)),
    E = {x | ∃ l, x - c l ∈ H l}

def finsetCardSumDef_4 {ι R : Type} [AddCommMonoid R] (y : ι → R) (I : Finset ι) : Prop :=
  2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧ ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def sumDef_177 {s L D : ℕ} (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ) (n : Fin s → ℕ) (z : Fin D → ℤ) : Prop :=
  ∀ r, ∑ i, C r i * (q i : ℤ) ^ n i + ∑ d, C' r d * z d = b r

def aux_decl_894 (L H : ℕ) : ℕ := L.factorial * (H + 1) ^ L

def auxDef_11604 (L H : ℕ) : ℕ := (L + 1) * aux_decl_894 L H * (H + 1)

def finsetSumDef_16 (A : ℕ → ℕ) (s : ℕ) : ℕ := ∑ m ∈ Finset.range (s + 1), A m

def auxDef_2431 (A : ℕ → ℕ) (s G P : ℕ) : ℕ :=
  (2 * G ^ (s + 1) * P ^ (s + 1)) ^ finsetSumDef_16 A s * G

def aux_decl_993 (A : ℕ → ℕ) (s L H : ℕ) : ℕ :=
  aux_decl_894 L H + (aux_decl_894 L H).factorial + (s + 2) * auxDef_2431 A s (auxDef_11604 L H) (H + 1)

def auxDef_8415 (A : ℕ → ℕ) (s L H : ℕ) : ℕ := (H + 1) + s * (H + 1) * (H + 1) ^ aux_decl_993 A s L H

def auxDef_6646 (A : ℕ → ℕ) (s L D H : ℕ) : ℕ :=
  aux_decl_993 A s L H + aux_decl_894 L H +
    L * aux_decl_894 L H * (auxDef_8415 A s L H + D * (H + 1) * aux_decl_894 L H)

section h_step_22916

variable {K : Type} [Field K] {N k : ℕ}

def matrixDef_80 (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) K)ˣ) (μ : Fin N → K),
    A = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal μ *
      ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)

def matrixListProdDef (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (n : Fin k → ℤ) : Matrix (Fin N) (Fin N) K :=
  B 0 * (List.ofFn fun i : Fin k =>
    ((A i ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) * B i.succ).prod

end h_step_22916

end aux_sym_5167.AuxNs191.AuxNs380
