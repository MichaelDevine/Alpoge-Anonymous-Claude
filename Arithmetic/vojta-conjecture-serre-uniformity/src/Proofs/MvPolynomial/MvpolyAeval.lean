module
public import Proofs.NumberField.NumberFieldPlaceMvpoly25

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One

def mvpolyAevalDef_59 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, aux_sym_388 g h → aeval y h = 0 → aeval w h = 0

abbrev auxDef_35 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def aux_sym_2944 {ι S : Type} {s s' r' : ℕ} (z : AuxNs4590 ι s s' r' S) : auxDef_35 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mvpolyDef_43 (ι : Type) (s s' r' : ℕ) : AuxNs4590 ι s s' r' (MvPolynomial (auxDef_35 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def auxDef_6097 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def auxDef_14122 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def auxDef_621 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def auxDef_4920 (N g W D l' : ℕ) : ℕ := 4 * (auxDef_14122 N W D l' + auxDef_621 N g + N * N + 4)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
