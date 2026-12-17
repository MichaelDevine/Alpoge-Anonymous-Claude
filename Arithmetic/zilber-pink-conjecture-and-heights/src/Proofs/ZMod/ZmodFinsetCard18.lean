module
public import Proofs.Matrix.MatrixNormFinsetDefs2
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Matrix.MatrixSubmoduleLinearMap50

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma aux_lem_21463 {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : aux_sym_9419 f) (hg : ∀ i, aux_sym_9419 (g · i)) :
    aux_sym_9419 fun x => f (g x) := by
  obtain ⟨i, φ, hφ⟩ := hf
  obtain ⟨j, ψ, hψ⟩ := hg i
  exact ⟨j, φ ∘ ψ, fun x => (hφ _).trans (congrArg φ (hψ x))⟩

lemma aux_sym_4497.aux_lem_31319 [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (H : @aux_sym_4497 Val.aux_sym_209 _ _ _ s α Φ) :
    aux_sym_4497 s α Φ :=
  aux_sym_4497.lift' (V := Val.aux_sym_209) (fun t => Empty.elim t) H

lemma card_sum_le_lem_62 {D T m : ℕ} {A : Type} [Fintype A] {f : (zmodDef T → A → F) → aux_sym_7418}
    (hf : ∀ u, aux_sym_2804 D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, aux_sym_2804 D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  have hc : card (zmodDef T → A → F) ≤ 2 ^ (card A * 2 ^ T) := by
    simp [ZMod.card, ← pow_mul]
  have := sum_le_of_card_lem_5 hc hf
  rwa [← add_mul, add_comm] at this

def auxDef_8573 (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma aux_eq_lem_1262 {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (aux_sym_294 (a = b) : aux_sym_7418) = aux_sym_294 ((auxDef_8573 X S S' a).1 = (auxDef_8573 X S S' b).1) *
      aux_sym_294 ((auxDef_8573 X S S' a).2 = (auxDef_8573 X S S' b).2) := by
  rw [aux_eq_lem_2442, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]

lemma card_eq_lem_187 [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    auxDef_2463 (card S) 0 fun x : zmodDef T → κ → F => aux_sym_294 ((fun g s => x g (l s)) = fun g s => x g (r s)) := by
  have hp : aux_sym_5976 (card S * 1) fun y : κ → F => aux_sym_294 (∀ s, y (l s) = y (r s)) :=
    card_lem_107 fun s => aux_sym_8141 ⟨l s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩
      fun a b _ => a = b
  exact (aux_sym_4497.aux_decl_367 (T := T) (I := Unit) hp).mono (by simp) le_rfl fun _ x => by
    simp [prod_eq_lem_128, funext_iff]

namespace aux_sym_4500
variable {aux_sym_2504 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → aux_sym_7418}

lemma aux_sym_287 (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (T' : Type) [Fintype T'] :
    aux_sym_4500 aux_sym_2504 h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * aux_sym_294 (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * aux_sym_294 (a.2 = b.2) := by
  have H' := (aux_sym_4500.aux_sym_234 (A := Unit) (m := 0) (T' := T') H (fun _ a b _ => aux_sym_294 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2) fun _ _ _ => by simpa using aux_le_lem_3759 _).aux_lem_512 (Equiv.prodComm T T')
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma aux_sym_194 (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (r : Z' → Z) {M : Z' → aux_sym_7418} (hM : ∀ z, AuxNs5954 (M z)) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z := by
  have H' := (aux_sym_4500.aux_sym_234 (A := Unit) (m := 0) (T' := Unit) H (fun z _ _ _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).aux_sym_2) fun z _ _ => by simpa using (hM z).aux_sym_9458).aux_lem_512 (Equiv.punitProd T).symm
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end aux_sym_4500

end
end aux_sym_4249.AuxNs385
