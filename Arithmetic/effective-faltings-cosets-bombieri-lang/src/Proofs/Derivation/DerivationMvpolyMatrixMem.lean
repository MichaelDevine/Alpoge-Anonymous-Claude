module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

variable {ι : Type} [DecidableEq ι]

def finsetOptionDef_12 (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def mvpolyFinsetOptionDef_3 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (finsetOptionDef_12 T) W)

def mvpolyMatrixFinsetDef_7 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

def mvpolyDetFinsetDef : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), mvpolyFinsetAevalDef_14 T ρ x → aeval x (mvpolyMatrixFinsetDef_7 T ρ).det ≠ 0

def derivationMvpolyDetDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (mvpolyMatrixFinsetDef_7 T ρ).det else 0

def AuxNs905 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def mvpolyFinsetCoeffDef_2 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → aux_sym_388 g W → ∃ β : {i // i ∉ T} →₀ ℕ, (mvpolyFinsetOptionDef_3 T W).coeff β ≠ 0 ∧ aux_sym_388 g ((mvpolyFinsetOptionDef_3 T W).coeff β) ∧
    ∀ β' ∈ (mvpolyFinsetOptionDef_3 T W).support, β.degree ≤ β'.degree

def AuxNs2955 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvpolyFinsetOptionDef_3 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def auxDef_999 : Prop := mvpolyDetFinsetDef → derivationMvpolyDetDef → AuxNs905 → mvpolyFinsetCoeffDef_2 →
  AuxNs2955 → mvpolyDef_202

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
