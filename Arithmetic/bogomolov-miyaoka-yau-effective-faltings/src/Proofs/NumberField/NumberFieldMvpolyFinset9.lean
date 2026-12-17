module
public import Proofs.General.AuxLemmas939
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7
public import Proofs.MvPolynomial.MvpolyAlgHomOptionEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev aux_sym_4987 (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def aux_sym_4987.aux_sym_153 : aux_sym_4987 r B := Sum.inl ()

def aux_sym_4987.aux_sym_271 (l : Fin (r + 1)) : aux_sym_4987 r B := Sum.inr (Sum.inl l)

def aux_sym_4987.aux_decl_310 (l : Fin (r + 1)) (b : B) : aux_sym_4987 r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def aux_sym_4987.shift (l : Fin (r + 1)) (b : B) : aux_sym_4987 r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def aux_sym_4987.aux_decl_265 (b : B) : aux_sym_4987 r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def aux_sym_9201 (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (aux_sym_4987 r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim aux_sym_4987.aux_sym_153 aux_sym_4987.aux_sym_271) q

theorem card_lem_19 :
    Fintype.card (aux_sym_4987 r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [aux_sym_4987, Fintype.card_sum, Fintype.card_prod]

theorem card_le_lem_349 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (aux_sym_4987 r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [card_lem_19]
  nlinarith

theorem option_aeval_eq_of_mvpoly_lem_11 {A : Type} [CommRing A] (v : aux_sym_4987 r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (aux_sym_9201 q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v aux_sym_4987.aux_sym_153)
      fun l => v (aux_sym_4987.aux_sym_271 l)) q := by
  rw [aux_sym_9201, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def mvpolyOptionDef_12 (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : aux_sym_4987 r B → MvPolynomial (aux_sym_4987 r B) ℤ
  | Sum.inl () => rename (fun _ => aux_sym_4987.aux_sym_153) μ
  | Sum.inr (Sum.inl l) => if l = o then X (aux_sym_4987.aux_sym_271 l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (aux_sym_4987.aux_decl_310 l b) * X (aux_sym_4987.aux_sym_271 b.1) - X (aux_sym_4987.aux_sym_271 l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (aux_sym_4987.shift l b) - 1 - X (aux_sym_4987.aux_decl_310 l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (aux_sym_4987.aux_decl_265 b) * X (aux_sym_4987.aux_sym_271 b.1) ^ e - aux_sym_9201 qs

def aux_sym_452 (o : Fin (r + 1)) : Finset (aux_sym_4987 r B) :=
  (Finset.univ.erase o).image aux_sym_4987.aux_sym_271

def aux_sym_6358 {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    aux_sym_4987 r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def auxDef_6495 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end aux_sym_7037

end AuxNs3019.AuxNs4389
