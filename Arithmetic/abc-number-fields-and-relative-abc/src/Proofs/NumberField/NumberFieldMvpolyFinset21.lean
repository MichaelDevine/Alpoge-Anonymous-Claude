import Proofs.NumberField.NumberFieldMvpolyCoeff2
import Proofs.NumberField.NumberFieldPlaceMvpoly132
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs14
import Proofs.WittVector.WittNumberFieldPlace25
import Proofs.MvPolynomial.Mvpoly46

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open aux_sym_4157 NumberField Height MvPolynomial Module
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def AuxNs4843 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : AuxNs400 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ aux_sym_388 g 𝓜.dl ∧ AuxNs4315 g 𝓜.W ∧
    (∀ f, AuxNs4315 g (𝓜.el f)) ∧ ∀ β, aux_sym_388 g (𝓜.P β)

structure AuxNs343 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] AuxNs343.fintype

def AuxNs343.AuxNs32 {σ : Type} (S : AuxNs343 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, aux_sym_388 g (S.H j)) ∧ ∀ i, aux_sym_388 g (S.R i)

def AuxNs343.aux_decl_202 {σ F : Type} (S : AuxNs343 σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def numberFieldSumDef_3 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  AuxNs6360 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end aux_sym_5167.V.aux_sym_7037
