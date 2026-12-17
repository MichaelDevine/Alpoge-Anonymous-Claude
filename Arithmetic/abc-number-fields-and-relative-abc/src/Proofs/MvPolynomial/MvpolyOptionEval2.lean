import Proofs.WittVector.WittNumberFieldPlace23
import Proofs.WittVector.WittNumberFieldMvpoly67

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V
open aux_sym_5167.V.aux_sym_309 (specialize)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3465 (mvpoly_lem_226 aux_lem_27481)
open aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs3550 (aux_lem_33424 aux_lem_8754 aux_sym_6714)
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs1390 (aux_sym_10023)
open aux_sym_5167.V.aux_sym_309.AuxNs5257 (eq_of_mvpoly_lem_119)
open aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987 (aux_sym_413)

variable {γ α β κ : Type}

def mvpolyOptionDef_19 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem of_mvpoly_option_lem_26 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (mvpolyOptionDef_19 den num ρ i) =
      mvpolyOptionDef_24 (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have aux_sym_1264 : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have aux_sym_3753 : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [mvpolyOptionDef_19, mvpolyOptionDef_24, hsub, aux_sym_1264, hmul, aux_sym_3753, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyOptionDef_19, mvpolyOptionDef_24, hsub, hmul, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyOptionDef_19, mvpolyOptionDef_24, eq_of_mvpoly_lem_119]

theorem of_mvpoly_option_lem_16 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : aux_sym_388 g den) (hnum : ∀ l, aux_sym_388 g (num l))
    (hρ : ∀ i, aux_sym_388 g (ρ i)) (i : Option (β ⊕ κ)) :
        aux_sym_388 (2 * g + 4) (mvpolyOptionDef_19 den num ρ i) := by
  rcases i with _ | l | i
  · simp only [mvpolyOptionDef_19]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (aux_sym_10023 (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := aux_lem_33424 (aux_sym_6714 (Nat.zero_le (1 + g)) aux_sym_413) h1
    exact aux_sym_6714 (by omega) (aux_lem_27481
        (aux_sym_6714 (by omega : 1 ≤ 1 + g + 1) (mvpoly_lem_226 _)) h2)
  · simp only [mvpolyOptionDef_19]
    exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_lem_8754 (aux_sym_10023 _ hden) (mvpoly_lem_226 _))
      (aux_sym_6714 (by omega) (aux_sym_10023 _ (hnum l))))
  · simp only [mvpolyOptionDef_19]
    exact aux_sym_6714 (by omega) (aux_sym_10023 _ (hρ i))

theorem eval_eq_zero_of_mvpoly_option_lem {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (mvpolyOptionDef_24 den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [mvpolyOptionDef_24, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [mvpolyOptionDef_24, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [mvpolyOptionDef_24, hr, hρ]

end aux_sym_5167.AuxNs1036
