module
public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.ZMod.ZmodFinsetCardLe13

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3990
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
variable {𝓛 : aux_sym_4874}

abbrev auxDef_10574 (𝓛 : aux_sym_4874) := zmodDef 𝓛.T → zmodDef (𝓛.l + 1) × Fin 𝓛.aux_sym_4055 → F

def auxDef_184 (δ : auxDef_10574 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else aux_sym_9032) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def aux_sym_4681 (δ : auxDef_10574 𝓛) (a : zmodDef 𝓛.T × Fin 𝓛.aux_sym_4055) : aux_sym_7815 (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma aux_eq_lem_754 (δ : auxDef_10574 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) : (fun a => 𝓛.auxDef_5156 (auxDef_184 δ xl aux_sym_9032) (a.1, .inr a.2)) = aux_sym_4681 δ := rfl

lemma aux_eq_zero_lem_56 (δ : auxDef_10574 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) (s : F) : 𝓛.aux_sym_8482 s (auxDef_184 δ xl aux_sym_9032) = if s = 0 then xl else aux_sym_9032 := by
  funext g p
  by_cases hs : s = 0 <;> simp [aux_sym_4874.aux_sym_8482, aux_sym_4874.auxDef_5156, auxDef_184, hs]

def AuxNs6310 (x : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) : Prop :=
  ∀ g (p : zmodDef (𝓛.l + 1) × 𝓛.aux_sym_4462), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma aux_eq_lem_6776 (g : zmodDef 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma aux_eq_lem_9057 {n : ℕ} (j : zmodDef (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma aux_iff_lem_1155 (δ : auxDef_10574 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) : AuxNs6310 (auxDef_184 δ xl aux_sym_9032) ↔ xl = aux_sym_9032 := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [auxDef_184, aux_eq_lem_6776, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, aux_eq_lem_9057] using this
  · rintro rfl g p
    simp [auxDef_184, aux_eq_lem_6776, aux_eq_lem_9057]

lemma card_lem_52 : @AuxNs5964 Val.aux_sym_209 _ _ (card 𝓛.aux_sym_360) fun x : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F => aux_sym_294 (AuxNs6310 x) := by
  let _ : Val := Val.aux_sym_209
  have h := aux_lem_20457 (T := 𝓛.T) (ι := 𝓛.aux_sym_360) <| card_lem_107 (J := zmodDef (𝓛.l + 1) × 𝓛.aux_sym_4462) fun p =>
    aux_sym_8141 (f := fun y : zmodDef 𝓛.T × 𝓛.aux_sym_360 → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) fun a b _ => a = b
  refine aux_lem_11290 h ?_ fun x => ?_
  · simp only [aux_sym_4874.aux_sym_360, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [prod_eq_lem_128]; exact aux_eq_lem_4920 (by simp [AuxNs6310])

lemma aux_lem_17654 {T s h₀ : ℕ} {ι : Type} {Θ : (zmodDef T → ι → F) → aux_sym_7418} (H : @AuxNs5964 Val.aux_sym_209 _ _ s Θ) :
    @AuxNs5964 Val.aux_sym_209 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.aux_sym_209
  have h := sum_lem_71 (B := Fin h₀) (aux_lem_22940 (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => aux_sym_9419.aux_sym_353 _)
  refine aux_lem_11290 h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma aux_lem_27442 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → ℤ}
    (H : @aux_sym_4497 Val.aux_sym_209 _ _ _ s α fun i x => (Ψ i x : aux_sym_7418)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.aux_sym_4055)
    (hy : 10 * (h₀ + card 𝓛.aux_sym_360 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, @AuxNs5964 Val.aux_sym_209 _ _ y U ∧ ∀ i, ∃ δ : auxDef_10574 𝓛, ∀ xl aux_sym_9032, U (auxDef_184 δ xl aux_sym_9032) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * aux_sym_294 (xl = aux_sym_9032) + Ψ i (auxDef_184 δ xl aux_sym_9032) : ℤ) : aux_sym_7418) := by
  let _ : Val := Val.aux_sym_209
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := zmodDef (𝓛.l + 1) × Fin 𝓛.aux_sym_4055)
    (hD.trans (by simpa using hα))
  let f : (𝓛.aux_sym_360 → F) → D ⊕ 𝓛.aux_sym_360 → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, aux_sym_9419 (f · j) := by rintro (a | p) <;> exact aux_sym_9419.aux_sym_353 _
  refine ⟨_, aux_lem_11290 (aux_lem_14232 (aux_lem_17654 (h₀ := h₀) card_lem_52) (aux_lem_22940 hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl aux_sym_9032 => ?_⟩
  have aux_sym_7472 : (fun g => f (auxDef_184 (fun g => Function.extend e (d i g) 0) xl aux_sym_9032 g)) =
      fun g => Sum.elim (d i g) (auxDef_184 (fun g => Function.extend e (d i g) 0) xl aux_sym_9032 g) := by
    funext g a; rcases a with a | p
    · simp [f, auxDef_184, e.injective.extend_apply]
    · rfl
  simp only [aux_sym_7472, hd, aux_eq_lem_4920 (aux_iff_lem_1155 _ xl aux_sym_9032)]
  by_cases h : xl = aux_sym_9032 <;> simp [h]

end
end aux_sym_4249.AuxNs385.AuxNs3990
