module
public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.ZMod.ZmodFinsetCardLe13
public import Proofs.Finset.FinsetCardOptionEqZero3

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma aux_sym_4497.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (zmodDef T → ι ⊕ κ → F) → aux_sym_7418}
    {Ψ : I → (zmodDef T → ι → F) → aux_sym_7418} (h : aux_sym_4497 s α Φ) (G : I → (zmodDef T → ι → F) → zmodDef T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = aux_sym_294 (b = G i x) * Ψ i x) : aux_sym_4497 (card κ + s) α Ψ :=
  h.aux_sym_39.mono le_rfl le_rfl fun i x => by simp only [e]; exact sum_eq_lem_921 (G i x) fun _ => Ψ i x

namespace AuxNs2139
variable (𝓛 : aux_sym_4874)

abbrev aux_sym_5668 := (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) × zmodDef (𝓛.l + 1)
abbrev aux_sym_5294 := Fin 𝓛.k₀ ⊕ 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1)
abbrev aux_sym_9075 := Fin (𝓛.H + 1 + 1) × 𝓛.aux_sym_4462 × zmodDef 𝓛.l
abbrev aux_sym_1212 := Fin (𝓛.H + 1) × 𝓛.aux_sym_2428 ⊕ 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ Fin 𝓛.aux_sym_9152
abbrev aux_sym_8656 := (aux_sym_5668 𝓛 ⊕ aux_sym_5294 𝓛 ⊕ aux_sym_9075 𝓛) ⊕ aux_sym_1212 𝓛

variable {𝓛}

def aux_decl_424 (p : aux_sym_3711 𝓛) (g : zmodDef 𝓛.T) : aux_sym_1212 𝓛 → F :=
  Sum.elim (fun k => p.aux_sym_6388 k.1 g k.2) (Sum.elim (fun k => p.aux_sym_110 (g, k.1) k.2)
    fun r => aux_sym_294 (p.aux_sym_935 (g, .inr (.inl (r, false))) ≠ none))
def auxDef_13158 (s : F) (w : zmodDef 𝓛.T → aux_sym_5668 𝓛 → F) : 𝓛.aux_sym_4990 := fun g k => w g (.inl k.1, Fin.cons s k.2)
def auxDef_2411 (w : zmodDef 𝓛.T → aux_sym_5668 𝓛 → F) (a : zmodDef 𝓛.T × Fin 𝓛.aux_sym_4055) : aux_sym_7815 (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def aux_sym_2838 (u : zmodDef 𝓛.T → aux_sym_9075 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.aux_sym_4990 := fun g k => u g (e, k)
def aux_sym_473 (p : aux_sym_3711 𝓛) (w : zmodDef 𝓛.T → aux_sym_5668 𝓛 → F) (γ : 𝓛.aux_sym_1905) (u : zmodDef 𝓛.T → aux_sym_9075 𝓛 → F) (g : zmodDef 𝓛.T) : aux_sym_8656 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (aux_decl_424 p g)

def auxDef_3334 (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ (𝓛.aux_sym_4462 ⊕ 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) × zmodDef 𝓛.l → aux_sym_8656 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma card_lem_142 [V : Val] {c : ℕ} (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (zmodDef 𝓛.T → aux_sym_8656 𝓛 → F) → aux_sym_7418, AuxNs5964 (c * card 𝓛.aux_sym_4462 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : aux_sym_3711 𝓛, p.AuxNs149 → ∀ w γ u, Θ (aux_sym_473 p w γ u) = p.auxDef_8937 s γ (auxDef_13158 s w) (aux_sym_2838 u e) := by
  obtain ⟨Θ, hΘ, aux_sym_6589⟩ := hn (zmodDef 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (auxDef_3334 s e k), aux_lem_11290 (AuxNs5964.lift (by let _ : Val := Val.aux_sym_209; exact aux_lem_22940 hΘ fun k => aux_sym_9419.aux_sym_353 (auxDef_3334 s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) t => aux_sym_473 p w γ u o.1 (auxDef_3334 s e (.inl (o.2, t)))) = p.aux_sym_110 := rfl
  have hk' (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) : (fun t => aux_sym_473 p w γ u o.1 (auxDef_3334 s e (.inl (o.2, t)))) = p.aux_sym_110 o := rfl
  show Θ (fun g k => aux_sym_473 p w γ u g (auxDef_3334 s e k)) = _
  rw [aux_sym_6589 _ (fun c' => by simp only [hk']; exact aux_sym_3711.aux_le_lem_10488 hb ok c') (fun o => by rw [hk']; exact aux_sym_3711.aux_lt_lem_584 hb ok o)]
  rw [hk]
  refine aux_eq_lem_4920 (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma aux_eq_lem_1503 [V : Val] : ∃ Θ : (zmodDef 𝓛.T → aux_sym_8656 𝓛 → F) → aux_sym_7418, AuxNs5964 (2 ^ (𝓛.l + 1) * (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055)) Θ ∧
    ∀ (p : aux_sym_3711 𝓛) w γ u, Θ (aux_sym_473 p w γ u) = p.auxDef_12734 γ (auxDef_2411 w) := by
  let P : zmodDef (𝓛.l + 1) × (Fin 𝓛.aux_sym_9152 ⊕ Fin 𝓛.aux_sym_4055) → (aux_sym_8656 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : aux_sym_5976 (2 ^ (𝓛.l + 1) * (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055)) fun y => aux_sym_294 (∀ j, P j y) := by
    refine aux_lem_18852 (card_lem_107 (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact aux_sym_8141 (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact aux_sym_8141 (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, aux_sym_294 (∀ j, P j (x g)),
    aux_lem_11290 (aux_lem_20457 (aux_lem_20789 hP fun i => ((0 : zmodDef 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (aux_sym_294 q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [aux_eq_lem_2840, aux_sym_7818, hq]
  dsimp only
  rw [prod_eq_lem_128]
  refine aux_eq_lem_4920 (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, aux_sym_473, aux_decl_424, auxDef_2411, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

def auxDef_13931 (c : Fin (𝓛.H + 1)) : 𝓛.aux_sym_8690 ⊕ Bool × 𝓛.aux_sym_6941 → aux_sym_8656 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma aux_lem_27496 (p : aux_sym_3711 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => aux_sym_473 p w γ u g (auxDef_13931 c i)) =
    aux_decl_351 (p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (aux_sym_2838 u c.castSucc)).1, (𝓛.aux_sym_10196 c (aux_sym_2838 u c.succ)).1))
      (𝓛.aux_sym_10196 c (aux_sym_2838 u c.castSucc)).2 (𝓛.aux_sym_10196 c (aux_sym_2838 u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end AuxNs2139

end
end aux_sym_4249.AuxNs385
