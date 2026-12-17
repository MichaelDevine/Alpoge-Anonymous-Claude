module

public import Proofs.Finset.FinsetSumProd6

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  aux_sym_2849 : Type
  [fin : Fintype aux_sym_2849]
  var : aux_sym_2849 → ℕ
  φ : aux_sym_2849 → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.aux_sym_209 : Val := ⟨0, Empty, nofun, nofun⟩
def Val.AuxNs149 (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.aux_sym_2849, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.AuxNs346 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.aux_sym_2849) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.aux_sym_2849, V'.AuxNs346 (V.var t) (V.φ t)

section
variable [V : Val]
abbrev aux_sym_6599 := Fin 3 ⊕ Fin V.a
abbrev aux_sym_1505 := ((Fin 3 → F) → SignType) ⊕ V.aux_sym_2849 × (F → F) × (Fin V.a → F → F)
def aux_sym_1505.ev (f : aux_sym_1505) (v : aux_sym_6599 → F) : aux_sym_7418 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def aux_sym_5976 {ι : Type} (s : ℕ) (Φ : (ι → F) → aux_sym_7418) : Prop :=
  ∃ (A aux_sym_10149 : Type) (_ : Fintype A) (_ : Fintype aux_sym_10149) (arg : aux_sym_10149 → aux_sym_6599 → ι ⊕ A) (rel : aux_sym_10149 → aux_sym_1505),
    card A ≤ s ∧ card aux_sym_10149 ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def AuxNs5964 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (zmodDef T → ι → F) → aux_sym_7418) : Prop :=
  ∃ (A aux_sym_10149 : Type) (_ : Fintype A) (_ : Fintype aux_sym_10149) (arg : aux_sym_10149 → aux_sym_6599 → zmodDef T × (ι ⊕ A)) (rel : aux_sym_10149 → aux_sym_1505),
    card A ≤ s ∧ card aux_sym_10149 ≤ s ∧ ∀ x, Θ x = ∑ u : zmodDef T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def aux_sym_4497 {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (zmodDef T → ι → F) → aux_sym_7418) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (zmodDef T → D ⊕ ι → F) → aux_sym_7418) (d : I → zmodDef T → D → F), card D ≤ α ∧ AuxNs5964 s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev auxDef_2463 {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (zmodDef T → ι → F) → aux_sym_7418) : Prop := aux_sym_4497 s α fun _ : Unit => Φ

abbrev aux_sym_7815 (l : ℕ) := zmodDef l → F
def aux_sym_1448 {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  aux_sym_5976 s fun x : ι × zmodDef l → F => f fun i p => x (i, p)
end

abbrev auxDef_9346 {ι : Type} (s : ℕ) (Φ : (ι → F) → aux_sym_7418) : Prop := @aux_sym_5976 Val.aux_sym_209 ι s Φ
def aux_sym_6047 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  auxDef_9346 s fun x : ι ⊕ κ → F => aux_sym_294 ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end aux_sym_4249.AuxNs385
