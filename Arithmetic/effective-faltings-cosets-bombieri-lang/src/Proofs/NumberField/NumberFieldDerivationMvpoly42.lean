module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly62
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

def AuxNs6548 (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, aux_sym_6190 g fun _ : Unit => t

def aux_decl_931 (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def AuxNs1889 (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  AuxNs2546 E W w ∧ ¬ aux_sym_6190 e fun t : T => w t

namespace AuxNs1802
variable (S : AuxNs1802)

def AuxNs87 (g : ℕ) (θ : S.k) : Prop :=
  S.AuxNs3915 g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.AuxNs3565 g Z h_step_41578 ζ T₀ ∧ S.aux_sym_2671 Z = Set.univ

structure AuxNs1184 (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.AuxStruct13 S.E)
  Q : S.G.AuxStruct13 Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.AuxNs3565 g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  aux_sym_10975 : S.ω.auxDef_5983 o η ∧ Q.AuxNs346 η ∧ ∀ l, aux_sym_9536 g (fun t : T => ξ t) (η l)
  fld_1642 : S.aux_sym_2671 (P - Q) = H
  aux_sym_8302 : ∃ o' b T', S.AuxNs3565 g (P - Q) o' b T'
  le : H ≤ S.aux_sym_9847 P
  aux_sym_1817 : AuxNs53 H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.aux_sym_9847 P, n • s ∈ H
  constants : AuxNs6548 g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E Ω (v a)
  aux_sym_1057 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.derivationDef_128 D P a = 0) → ∀ l, D (η l) = 0
  aux_sym_3575 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ x ∈ S.aux_sym_2671 P) ∧ (x ∈ H ↔ S.aux_sym_47 τ x ∈ H)

end AuxNs1802
end AuxNs3019.AuxNs3294
