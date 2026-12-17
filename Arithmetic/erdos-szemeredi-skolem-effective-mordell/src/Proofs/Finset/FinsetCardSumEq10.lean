module

public import Proofs.Finset.FinsetCard17
public import Proofs.Finset.FinsetCardSum14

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

lemma sum_eq_lem_556 {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → aux_sym_7418) :
    ∑ b, aux_sym_294 (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [aux_sym_7818 fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, aux_eq_lem_2840 rfl, one_mul]

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} {p : aux_sym_3711 𝓛} {w : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) → aux_sym_7815 (𝓛.l + 1)}

lemma aux_eq_lem_10322 (s : F) (γ : 𝓛.aux_sym_1905) (sg : 𝓛.aux_sym_4990) :
    p.auxDef_8937 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = aux_sym_294 (sg = p.aux_sym_238 w s) *
      aux_sym_294 (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.auxDef_12911 w (Fin.cons s j) (g, .inr r)) := by
  rw [auxDef_8937, aux_eq_lem_2442]
  refine aux_eq_lem_4920 ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : zmodDef 𝓛.T → 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1) → F) (t : zmodDef 𝓛.T × Fin 𝓛.aux_sym_9152) : aux_sym_7815 (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma aux_lem_23084 (κ : zmodDef 𝓛.T → Fin 𝓛.k₀ → F) (β : zmodDef 𝓛.T → 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1) → F) :
    p.auxDef_12734 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (aux_sym_294 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.auxDef_12911 w (Fin.cons 0 j) (g, .inr r)) *
        aux_sym_294 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.auxDef_12911 w (Fin.cons 1 j) (g, .inr r))) =
    aux_sym_294 (β = p.aux_sym_5047 w (tags β)) * aux_sym_294 (∀ t, p.aux_sym_935 (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [auxDef_12734, aux_eq_lem_2442, aux_eq_lem_2442, aux_eq_lem_2442]
  refine aux_eq_lem_4920 ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma prod_lem_19 (hp : p.AuxNs149) (hψ : p.AuxNs835) (E : (𝓛.aux_sym_1456 → F) → aux_sym_7418) {y : zmodDef 𝓛.T × Fin 𝓛.aux_sym_9152 → aux_sym_7815 (𝓛.l + 1)}
    {γ : 𝓛.aux_sym_1905} (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k) :
    ∏ c, 𝓛.aux_decl_164 (prodDef_15 E) (p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1)) =
      ∏ j, E (p.aux_sym_3054 w y j) := by
  simp only [aux_sym_7823 hp hψ hγ, prodDef_15, Fintype.prod_prod_type]
  exact prod_comm

lemma sum_prod_eq_lem_31 (hp : p.AuxNs149) (hψ : p.AuxNs835) (E : (𝓛.aux_sym_1456 → F) → aux_sym_7418) (κ : zmodDef 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : zmodDef 𝓛.T → 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.aux_sym_4990,
      p.auxDef_12734 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.auxDef_8937 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.auxDef_8937 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.aux_decl_164 (prodDef_15 E) (p.aux_sym_3836 c (fun g => Sum.elim (κ g) (β g),
            (𝓛.aux_sym_10196 c (sg c.castSucc)).1, (𝓛.aux_sym_10196 c (sg c.succ)).1)) *
          aux_sym_294 ((𝓛.aux_sym_10196 c (sg c.castSucc)).2 = (𝓛.aux_sym_10196 c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_eq_lem_556 (p.aux_sym_5047 w) tags (fun _ => rfl) fun y =>
    aux_sym_294 (∀ t, p.aux_sym_935 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.aux_sym_3054 w y j))
  have h_step_39849 := 𝓛.sum_prod_eq_lem_15 (p.aux_sym_238 w 0) (p.aux_sym_238 w 1) fun c a b =>
    𝓛.aux_decl_164 (prodDef_15 E) (p.aux_sym_3836 c (fun g => Sum.elim (κ g) (β g), a, b))
  have h_step_29410 : aux_sym_294 (β = p.aux_sym_5047 w (tags β)) * ∏ j, E (p.aux_sym_3054 w (tags β) j) = aux_sym_294 (β = p.aux_sym_5047 w (tags β)) *
      ∏ c, 𝓛.aux_decl_164 (prodDef_15 E) (p.aux_sym_3836 c (fun g => Sum.elim (κ g) (β g),
        (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1)) := by
    by_cases h : β = p.aux_sym_5047 w (tags β)
    · rw [prod_lem_19 hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [aux_sym_7818 h, zero_mul, zero_mul]
  rw [mul_left_comm, h_step_29410, ← mul_assoc, mul_comm (aux_sym_294 _) (aux_sym_294 _), ← aux_lem_23084 κ β, ← h_step_39849, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [aux_eq_lem_10322, Sum.elim_inr]
  ring
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
