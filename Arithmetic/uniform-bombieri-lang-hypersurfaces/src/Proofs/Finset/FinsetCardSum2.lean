module

public import Proofs.Finset.FinsetCardSum28

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs57
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma aux_lem_6987 {D i u m : ℕ} {p : AuxNs841} {X X' A : Type} [Fintype A] {f : X → aux_sym_7418} {f' : X → A → aux_sym_7418}
    {n : X → A → Bool → ℕ} (h : AuxNs408 D i p u m f f' n) (r : X' → X) :
    AuxNs408 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma aux_lem_10133 {p : AuxNs841} {h u u' σ : ℕ} (H : p.AuxNs1035 h u σ) (e : u' ≤ u) : p.AuxNs1035 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_eq_lem_186 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def AuxNs2327 {aux_sym_8743 A : Type} [Fintype aux_sym_8743] (n : A → Bool → ℕ) (σ : ℕ) (a : aux_sym_8743 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma sum_prod_of_card_lem_6 {aux_sym_2504 : Frame} {h i c u m m' σ : ℕ} {p : AuxNs841} {Z aux_sym_3548 aux_sym_8743 X A₁ A₂ : Type} [Fintype Z] [Fintype aux_sym_3548]
    [Fintype aux_sym_8743] [Fintype A₁] [Fintype A₂] {f : X → aux_sym_7418} {F₁ : X → A₁ → aux_sym_7418} {G : X × A₁ → A₂ → aux_sym_7418}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : AuxNs408 aux_sym_2504.D i p u m f F₁ fun _ => n₁)
    (E₂ : AuxNs408 aux_sym_2504.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : aux_sym_2504.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card aux_sym_8743 * (m' + m + u * (p.m + 2)) + aux_sym_2504.s ≤ h)
    (hp : p.AuxNs1035 h (card aux_sym_8743 * u) σ) (ρ : Z × aux_sym_3548 × aux_sym_3548 → aux_sym_8743 → X) :
    aux_sym_4500 aux_sym_2504 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : aux_sym_8743 → A₁, ∑ y₂ : aux_sym_8743 → A₂,
      aux_sym_294 (AuxNs2327 n₁ σ y₁ ∧ AuxNs2327 n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card aux_sym_8743 * m' + card aux_sym_8743 * m) + card aux_sym_8743 * u * (p.m + 2) + aux_sym_2504.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have aux_sym_5369 : aux_sym_2504.Flat i (i + 1) h := hF.aux_sym_60 le_rfl (by omega) (by omega)
  have aux_sym_4354 : aux_sym_2504.Flat (i + 1) (i + 1 + 1) h := hF.aux_sym_60 (by omega) (by omega) le_rfl
  have R₁ := (AuxNs408.aux_decl_100 fun t : aux_sym_8743 => aux_lem_6987 E₁ fun x => ρ x t).rw (h := h) (c := c) aux_sym_5369 (by omega) hp
  have hn : ∀ _ : Z × aux_sym_3548 × aux_sym_3548, ∑ y₁ : aux_sym_8743 → A₁, aux_sym_2804 aux_sym_2504.D (aux_sym_294 (AuxNs2327 n₁ σ y₁)) ≤ 2 ^ (card aux_sym_8743 * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => aux_le_lem_3759 _).trans ?_
    rw [card_univ, card_eq_lem_186, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((AuxNs408.aux_decl_100 fun t : aux_sym_8743 => aux_lem_6987 E₂ fun x : aux_sym_8743 → X × A₁ => x t).aux_sym_234
    (fun _ y₁ => aux_sym_294 (AuxNs2327 n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2) hn).rw
    (h := h) (c := c) aux_sym_4354 hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, aux_eq_lem_2442, and_comm]
  rfl

end
end aux_sym_4249.AuxNs385.AuxNs57
