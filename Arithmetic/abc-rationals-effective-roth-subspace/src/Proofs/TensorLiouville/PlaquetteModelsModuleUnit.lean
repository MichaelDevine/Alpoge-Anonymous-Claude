module

public import Proofs.TensorLiouville.PlaquetteModelsIndicator

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  IsPolynomialRingsExistsPred124 : Type
  [fin : Fintype IsPolynomialRingsExistsPred124]
  var : IsPolynomialRingsExistsPred124 → ℕ
  φ : IsPolynomialRingsExistsPred124 → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.witt_subspace_exists_lem_2 : Val := ⟨0, Empty, nofun, nofun⟩
def Val.ConvexMeasureSitesNs2 (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.IsPolynomialRingsExistsPred124, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.ConvexMeasureNs74 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.IsPolynomialRingsExistsPred124) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.IsPolynomialRingsExistsPred124, V'.ConvexMeasureNs74 (V.var t) (V.φ t)

section
variable [V : Val]
abbrev ArtinGaloisNs1916 := Fin 3 ⊕ Fin V.a
abbrev CoreArithmeticNs638 := ((Fin 3 → F) → SignType) ⊕ V.IsPolynomialRingsExistsPred124 × (F → F) × (Fin V.a → F → F)
def CoreArithmeticNs638.ev (f : CoreArithmeticNs638) (v : ArtinGaloisNs1916 → F) : ConvexMeasureNs1494 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def TensorLiouvilleNs122 {ι : Type} (s : ℕ) (Φ : (ι → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (A ArtinGaloisNs2926 : Type) (_ : Fintype A) (_ : Fintype ArtinGaloisNs2926) (arg : ArtinGaloisNs2926 → ArtinGaloisNs1916 → ι ⊕ A) (rel : ArtinGaloisNs2926 → CoreArithmeticNs638),
    card A ≤ s ∧ card ArtinGaloisNs2926 ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def TensorLiouvilleNs180 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (A ArtinGaloisNs2926 : Type) (_ : Fintype A) (_ : Fintype ArtinGaloisNs2926) (arg : ArtinGaloisNs2926 → ArtinGaloisNs1916 → BitHypercube T × (ι ⊕ A)) (rel : ArtinGaloisNs2926 → CoreArithmeticNs638),
    card A ≤ s ∧ card ArtinGaloisNs2926 ≤ s ∧ ∀ x, Θ x = ∑ u : BitHypercube T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def CoreArithmeticNs1730 {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (BitHypercube T → D ⊕ ι → F) → ConvexMeasureNs1494) (d : I → BitHypercube T → D → F), card D ≤ α ∧ TensorLiouvilleNs180 s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev IsTensorLiouvilleEqPred28 {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (BitHypercube T → ι → F) → ConvexMeasureNs1494) : Prop := CoreArithmeticNs1730 s α fun _ : Unit => Φ

abbrev ArtinGaloisJoinNs (l : ℕ) := BitHypercube l → F
def ArtinGaloisNs444 {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  TensorLiouvilleNs122 s fun x : ι × BitHypercube l → F => f fun i p => x (i, p)
end

abbrev IsTensorLiouvilleEqPred58 {ι : Type} (s : ℕ) (Φ : (ι → F) → ConvexMeasureNs1494) : Prop := @TensorLiouvilleNs122 Val.witt_subspace_exists_lem_2 ι s Φ
def CoreArithmeticNs2252 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  IsTensorLiouvilleEqPred58 s fun x : ι ⊕ κ → F => propIndicator ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end PlacedTensorLiouville.PlaquetteModels
