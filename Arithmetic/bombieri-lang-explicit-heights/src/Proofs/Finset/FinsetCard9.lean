module

public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.Finset.FinsetCardSumLe7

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
  simp [aux_sym_4874.aux_sym_8482, aux_sym_4874.auxDef_5156, auxDef_184]

def AuxNs6310 (x : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) : Prop :=
  ∀ g (p : zmodDef (𝓛.l + 1) × 𝓛.aux_sym_4462), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma aux_iff_lem_1155 (δ : auxDef_10574 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) : AuxNs6310 (auxDef_184 δ xl aux_sym_9032) ↔ xl = aux_sym_9032 := by
  have ht : ∀ j : zmodDef (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : zmodDef (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [auxDef_184, ht] using this
  · rintro rfl g p
    simp [auxDef_184, ht]

lemma card_lem_52 : @AuxNs5964 Val.aux_sym_209 _ _ (card 𝓛.aux_sym_360) fun x : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F => aux_sym_294 (AuxNs6310 x) := by
  let _ := Val.aux_sym_209
  refine aux_lem_11290 (aux_lem_20457 (card_lem_107 fun p : zmodDef (𝓛.l + 1) × 𝓛.aux_sym_4462 =>
    aux_sym_8141 (aux_sym_9419.aux_sym_353 (0, (p.1, .inl p.2))) (aux_sym_9419.aux_sym_353 (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (aux_sym_9419.aux_sym_353 (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_eq_lem_128, add_zero, AuxNs6310]

lemma aux_lem_17654 {T s h₀ : ℕ} {ι : Type} {Θ : (zmodDef T → ι → F) → aux_sym_7418} (H : @AuxNs5964 Val.aux_sym_209 _ _ s Θ) :
    @AuxNs5964 Val.aux_sym_209 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.aux_sym_209
  refine aux_lem_11290 (sum_lem_71 (B := Fin h₀) (aux_lem_22940 (f := fun x i => x (.inl i)) H fun _ => aux_sym_9419.aux_sym_353 _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma aux_lem_27442 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → ℤ}
    (H : @aux_sym_4497 Val.aux_sym_209 _ _ _ s α fun i x => (Ψ i x : aux_sym_7418)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.aux_sym_4055)
    (hy : 10 * (h₀ + card 𝓛.aux_sym_360 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, @AuxNs5964 Val.aux_sym_209 _ _ y U ∧ ∀ i, ∃ δ : auxDef_10574 𝓛, ∀ xl aux_sym_9032, U (auxDef_184 δ xl aux_sym_9032) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * aux_sym_294 (xl = aux_sym_9032) + Ψ i (auxDef_184 δ xl aux_sym_9032) : ℤ) : aux_sym_7418) := by
  let _ := Val.aux_sym_209
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := zmodDef (𝓛.l + 1) × Fin 𝓛.aux_sym_4055)
    (by simpa using hD.trans hα)
  have h_step_52128 := aux_lem_22940 (f := fun x : 𝓛.aux_sym_360 → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact aux_sym_9419.aux_sym_353 _)
  refine ⟨_, aux_lem_11290 (aux_lem_14232 (aux_lem_17654 (h₀ := h₀) card_lem_52) h_step_52128) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl aux_sym_9032 => ?_⟩⟩
  have e : ∀ g a, auxDef_184 (fun g => Function.extend em (d i g) 0) xl aux_sym_9032 g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, aux_iff_lem_1155]
  by_cases q : xl = aux_sym_9032 <;> simp [q]

end
end aux_sym_4249.AuxNs385.AuxNs3990
