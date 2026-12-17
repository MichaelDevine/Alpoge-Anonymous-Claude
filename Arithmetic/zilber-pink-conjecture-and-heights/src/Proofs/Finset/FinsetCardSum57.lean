module
public import Proofs.Finset.FinsetCardSum73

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
    AuxNs408 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma aux_lem_10133 {p : AuxNs841} {h u u' σ : ℕ} (H : p.AuxNs1035 h u σ) (e : u' ≤ u) : p.AuxNs1035 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_eq_lem_186 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def AuxNs2327 {aux_sym_8743 A : Type} [Fintype aux_sym_8743] (n : A → Bool → ℕ) (σ : ℕ) (a : aux_sym_8743 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma sum_prod_of_card_lem_6 {aux_sym_2504 : Frame} {h i c u m m' σ : ℕ} {p : AuxNs841} {Z aux_sym_3548 aux_sym_8743 X A₁ A₂ : Type} [Fintype Z] [Fintype aux_sym_3548]
    [Fintype aux_sym_8743] [Fintype A₁] [Fintype A₂] {f : X → aux_sym_7418} {F₁ : X → A₁ → aux_sym_7418} {G : X × A₁ → A₂ → aux_sym_7418}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : AuxNs408 aux_sym_2504.D i p u m f F₁ fun _ => n₁)
    (E₂ : AuxNs408 aux_sym_2504.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : aux_sym_2504.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card aux_sym_8743 * (m' + m + u * (p.m + 2)) + aux_sym_2504.s ≤ h)
    (hp : p.AuxNs1035 h (card aux_sym_8743 * u) σ) (ρ : Z × aux_sym_3548 × aux_sym_3548 → aux_sym_8743 → X) :
    aux_sym_4500 aux_sym_2504 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : aux_sym_8743 → A₁, ∑ y₂ : aux_sym_8743 → A₂,
      aux_sym_294 (AuxNs2327 n₁ σ y₁ ∧ AuxNs2327 n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.aux_sym_60 le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.aux_sym_60 (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (AuxNs408.aux_decl_100 fun t => aux_lem_6987 E₁ fun q : Z × aux_sym_3548 × aux_sym_3548 => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card aux_sym_8743 * m')]) hp
  have hn : ∀ q : Z × aux_sym_3548 × aux_sym_3548, ∑ y₁ : aux_sym_8743 → A₁, aux_sym_2804 aux_sym_2504.D (aux_sym_294 (AuxNs2327 n₁ σ y₁) : aux_sym_7418) ≤ 2 ^ (card aux_sym_8743 * m') := by
    intro q
    calc ∑ y₁ : aux_sym_8743 → A₁, aux_sym_2804 aux_sym_2504.D (aux_sym_294 (AuxNs2327 n₁ σ y₁) : aux_sym_7418) ≤ ∑ h_step_53574 : aux_sym_8743 → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => aux_le_lem_3759 _
      _ = card (aux_sym_8743 → A₁) := by simp
      _ ≤ 2 ^ (card aux_sym_8743 * m') := by
          rw [card_eq_lem_186, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (AuxNs408.aux_decl_100 fun t => aux_lem_6987 E₂ fun x : (Z × aux_sym_3548 × aux_sym_3548) × (aux_sym_8743 → A₁) => (ρ x.1 t, x.2 t)).aux_sym_234
    (fun _ y₁ => aux_sym_294 (AuxNs2327 n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold aux_sym_294; split_ifs; exacts [by exact_mod_cast AuxNs6840.aux_lem_279 (1 : ℤ), AuxNs6840.aux_sym_256]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [AuxNs2327, ← mul_assoc, aux_eq_lem_2442, and_comm]

end
end aux_sym_4249.AuxNs385.AuxNs57
