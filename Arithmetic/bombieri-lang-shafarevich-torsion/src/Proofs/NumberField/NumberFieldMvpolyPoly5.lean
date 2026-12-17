module
public import Proofs.NumberField.NumberFieldMvpolyFinrank63

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def aux_sym_3855 {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def AuxNs3787 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, aux_sym_388 g (Y i)) →
  (∃ t : ℕ, t ≤ aux_sym_5167.AuxNs333.auxDef_6344 M g ∧ aux_sym_5167.AuxNs333.mvpolyAevalDef_79 (fun i => rename aux_sym_3855 (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ aux_sym_5167.AuxNs333.auxDef_6344 M g ∧
      (∀ k, aux_sym_388 (aux_sym_5167.AuxNs333.auxDef_6344 M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def AuxNs4249 : Prop := aux_sym_5167.AuxNs333.AuxNs1504 → AuxNs3787

def mvpolyPolyAlgHomDef_7 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, aux_sym_388 g (Y i)) →
  aux_sym_5167.AuxNs333.mvpolyAevalDef_79 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ aux_sym_5167.AuxNs333.auxDef_6344 M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ aux_sym_5167.AuxNs333.auxDef_6344 M g ∧
        (∀ k, aux_sym_388 (aux_sym_5167.AuxNs333.auxDef_6344 M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def AuxNs480 : Prop := AuxNs3787 → mvpolyPolyAlgHomDef_7

def AuxNs2839 : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, aux_sym_388 B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def AuxNs6101 : Prop := mvpolyPolyAlgHomDef_7 → AuxNs2839 → aux_sym_5167.AuxNs333.sumDef_136

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
