module
public import Proofs.NumberField.NumberFieldMvpolyFinrank13

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409

open MvPolynomial NumberField aux_sym_5167.AuxNs4620

abbrev finsetDef_439 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev finsetDef_287 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev AuxStruct9 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := finsetDef_439 k n T ⊕ finsetDef_287 k n T

def finsetDef_248 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : AuxStruct9 k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def auxDef_3248 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (AuxStruct9 k n T) ℤ :=
  Fin.cases 0 (fun j => X (finsetDef_248 n T j)) a

def mvpolyFinsetDef_17 {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    finsetDef_287 k n T → MvPolynomial (AuxStruct9 k n T) ℤ
  | .inl b => rename (finsetDef_248 n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + auxDef_3248 n T p.2

def finsetDef_245 {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : AuxStruct9 k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - aux_decl_388 ρ p.2

def aux_sym_5633 {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : finsetDef_439 k n T → AuxStruct9 k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def numberFieldPlaceIdealDef_3 {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : finsetDef_439 k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409
