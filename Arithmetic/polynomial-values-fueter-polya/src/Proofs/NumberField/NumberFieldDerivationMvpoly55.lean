module
public import Proofs.NumberField.NumberFieldPolyFinrank2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs10

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField Height IsDedekindDomain Real Module MvPolynomial aux_sym_4157 aux_sym_5167.AuxNs3151.AuxNs4317

def auxDef_7524 {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def auxDef_3841 {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def aux_sym_9001 {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def mvpolyDef_140 {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (auxDef_7524 j)) a

def finsetDef_19 (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def mvpolyProdDef_12 (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (auxDef_7524 j)) * (∏ p ∈ finsetDef_19 k, (X (auxDef_7524 p.1) - X (auxDef_7524 p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (auxDef_3841 i) - mvpolyDef_140 a)

def cardDef_128 (k n : ℕ) : ℕ := (k + 1) + (finsetDef_19 k).card + n * (k + 2)

theorem aux_lem_6574 (k n : ℕ) : (mvpolyProdDef_12 k n).IsHomogeneous (cardDef_128 k n) := by
  have aux_sym_8385 : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (auxDef_3841 i) - mvpolyDef_140 a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (auxDef_7524 j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (auxDef_7524 (n := n) j))
  have h2 := IsHomogeneous.prod (finsetDef_19 k) (fun p => (X (auxDef_7524 p.1) - X (auxDef_7524 p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (auxDef_3841 i) - mvpolyDef_140 a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => aux_sym_8385 i a))
  have := (h1.mul h2).mul h3
  simpa [mvpolyProdDef_12, cardDef_128, mul_comm] using this

def derivationAevalDef_8 {k n : ℕ} (Q : AuxNs6245 (k + n)) {d : ℕ} (aux_sym_1508 : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (mvpolyProdDef_12 k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  intermediate_field_fld_3 := Q.intermediate_field_fld_3
  n := d
  aux_sym_1508 := aux_sym_1508
  r := 1
  g := fun _ => mvpolyProdDef_12 k n
  deg := fun _ => cardDef_128 k n
  homogeneous := fun _ => aux_lem_6574 k n
  proper := ⟨0, hg⟩

def numberFieldMvpolyFinrankDef_122 : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (auxDef_7524 (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (aux_sym_9001 ρ x) q ≠ 0 →
          ∑ i, auxDef_13439 ρ (x i) ≤ sumDef_93 (auxDef_7956 ρ ∪ ⋃ i, auxDef_8720 ρ (x i)) +
            ε * logHeight (aux_sym_9001 ρ x) + log |(discr L : ℝ)| + e * C

end aux_sym_5167.AuxNs4620
