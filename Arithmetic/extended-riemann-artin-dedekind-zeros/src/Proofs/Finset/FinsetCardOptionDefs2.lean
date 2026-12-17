module

public import Proofs.Finset.FinsetCardOption84
public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.Finset.LogFinsetCardLe18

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

structure aux_sym_4874 where
  (T' l T H π b aux_sym_4644 aux_sym_9152 aux_sym_4055 k₀ : ℕ)
  ε : zmodDef T' × zmodDef (l + 1) ≃+ zmodDef T
  (aux_sym_5425 aux_sym_899 aux_sym_9112 : Type)
  [aux_sym_7635 : Fintype aux_sym_5425] [aux_sym_4725 : Fintype aux_sym_899] [aux_sym_5959 : Fintype aux_sym_9112]
  ψ : (zmodDef T × Fin (H + 1) × Fin π → Fin b → F) → zmodDef T × Fin (H + 1) × Fin π →
    zmodDef T × (Fin (H + 1) × Fin π ⊕ Fin aux_sym_4644)
  cn : Fin (H + 1) × Fin π ⊕ Fin aux_sym_9152 × Bool ⊕ Fin aux_sym_4055 ↪ zmodDef T
attribute [instance] aux_sym_4874.aux_sym_7635 aux_sym_4874.aux_sym_4725 aux_sym_4874.aux_sym_5959

namespace aux_sym_4874
variable (𝓛 : aux_sym_4874)
abbrev aux_sym_4462 := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev AuxStruct196 := zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055)
abbrev aux_sym_2924 := zmodDef 𝓛.T × Fin (𝓛.H + 1) × 𝓛.aux_sym_5425
abbrev AuxStruct224 := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev auxDef_12035 := Fin 𝓛.aux_sym_4644 ⊕ Fin 𝓛.aux_sym_9152 ⊕ Fin 𝓛.aux_sym_4055
abbrev aux_sym_8743 := 𝓛.aux_sym_5425 × 𝓛.aux_sym_9112 ⊕ Fin 𝓛.π ⊕ Fin 𝓛.aux_sym_4644 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055
abbrev aux_sym_2428 := 𝓛.aux_sym_5425 × 𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_8743 × (Bool ⊕ 𝓛.AuxStruct224)
abbrev aux_sym_8690 := 𝓛.aux_sym_2428 ⊕ 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × zmodDef 𝓛.l
abbrev aux_sym_6941 := Fin 𝓛.H × Fin 𝓛.π × zmodDef 𝓛.l
abbrev aux_sym_4990 := zmodDef 𝓛.T → 𝓛.aux_sym_4462 × zmodDef 𝓛.l → F
abbrev auxDef_8529 := zmodDef 𝓛.T → Fin 𝓛.π × zmodDef 𝓛.l → F
abbrev aux_sym_1905 := zmodDef 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1) → F
abbrev aux_sym_360 := zmodDef (𝓛.l + 1) × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055)
abbrev aux_sym_1456 := 𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × zmodDef (𝓛.l + 1)

def aux_sym_10196 (c : Fin (𝓛.H + 1)) : 𝓛.aux_sym_4990 ≃ 𝓛.auxDef_8529 × (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def aux_sym_293 (n : 𝓛.AuxStruct196) : 𝓛.AuxStruct224 → F := Sum.elim n.1 (𝓛.cn n.2)
def auxDef_5156 (x : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) (o : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055)) : aux_sym_7815 (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def aux_sym_8482 (s : F) (x : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) : 𝓛.aux_sym_4990 := fun g p => 𝓛.auxDef_5156 x (g, .inl p.1) (Fin.cons s p.2)
def aux_decl_714 : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | aux_sym_8261 (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, aux_sym_8261 (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → aux_sym_8261 (k o) = p.1
def cardDef_81 (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (zmodDef 𝓛.T → 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ (𝓛.aux_sym_4462 ⊕ 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) × Kv → F) → aux_sym_7418,
    @AuxNs5964 Val.aux_sym_209 _ _ (c * card 𝓛.aux_sym_4462 * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 | aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : zmodDef 𝓛.T × 𝓛.aux_sym_4462, aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = aux_sym_294 (∀ g p v, x g (.inr (.inr p, v)) = aux_sym_864 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def aux_sym_3743 (x : 𝓛.aux_sym_8690 → F) (sl : (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) (i : 𝓛.aux_sym_8743) (j : zmodDef (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def aux_decl_164 (Φ : (zmodDef 𝓛.T → 𝓛.aux_sym_5425 × 𝓛.aux_sym_1456 → F) → aux_sym_7418) (x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) : aux_sym_7418 :=
  ∑ sl : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F,
    aux_sym_294 (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (auxDef_5452 (fun g (p : 𝓛.aux_sym_8743 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ zmodDef (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.aux_sym_3743 (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end aux_sym_4874

def prodDef_15 {T : ℕ} {J aux_sym_1456 : Type} [Fintype J] (E : (aux_sym_1456 → F) → aux_sym_7418) (x : zmodDef T → J × aux_sym_1456 → F) : aux_sym_7418 :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure aux_sym_3711 (𝓛 : aux_sym_4874) where
  aux_sym_2767 : 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F
  src : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option 𝓛.AuxStruct196

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} (p : aux_sym_3711 𝓛)
def aux_sym_935 (n : 𝓛.AuxStruct196) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def aux_sym_110 (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) : Fin 𝓛.b → F := aux_sym_7789 𝓛.b ((p.aux_sym_935 (o.1, .inl o.2)).elim 0 Fin.val)
def AuxNs149 : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.aux_sym_935 (g, .inl q) ≠ none) ∧ (∀ g a, p.aux_sym_935 (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.aux_sym_935 (g, .inr (.inl (r, false))) = none ↔ p.aux_sym_935 (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 | p.aux_sym_935 (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.aux_sym_1456 → F) → aux_sym_7418) (w : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) → aux_sym_7815 (𝓛.l + 1)) : aux_sym_7418 :=
  ∑ y : zmodDef 𝓛.T × Fin 𝓛.aux_sym_9152 → aux_sym_7815 (𝓛.l + 1),
    aux_sym_294 (∀ t, p.aux_sym_935 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.aux_sym_2767 j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def aux_sym_259 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) : 𝓛.aux_sym_8743 → Option 𝓛.AuxStruct196 :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, .inr r) ∧ p.aux_sym_935 (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.aux_sym_935 (g, .inr u) = some c then some (g, .inr u) else none))
def aux_sym_6388 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) : 𝓛.aux_sym_2428 → F :=
  Sum.elim (fun k => p.aux_sym_2767 (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => aux_sym_294 (p.aux_sym_259 c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.aux_sym_259 c g k.1).elim 0 𝓛.aux_sym_293)
def auxDef_8937 (s : F) (γ : 𝓛.aux_sym_1905) (x sg : 𝓛.aux_sym_4990) : aux_sym_7418 :=
  aux_sym_294 (∀ g j, (∀ q, sg g (q, j) = aux_sym_864 (fun _ => 1) (𝓛.ψ p.aux_sym_110) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = aux_sym_864 (fun _ => 1) (𝓛.ψ p.aux_sym_110) (fun o => x o.1 (o.2, j)) (g, .inr r))
def auxDef_12734 (γ : 𝓛.aux_sym_1905) (w : zmodDef 𝓛.T × Fin 𝓛.aux_sym_4055 → aux_sym_7815 (𝓛.l + 1)) : aux_sym_7418 :=
  aux_sym_294 (∀ g j, (∀ r, p.aux_sym_935 (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def aux_sym_3836 (c : Fin (𝓛.H + 1)) (z : 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529) (g : zmodDef 𝓛.T) : 𝓛.aux_sym_8690 → F :=
  Sum.elim (p.aux_sym_6388 c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def aux_decl_451 (g : zmodDef 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
    (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.aux_sym_2767 (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.aux_sym_293 n))
    fun k => (p.aux_sym_935 (g, k.1)).elim 0 fun c => k.2.elim 1 (aux_sym_7789 𝓛.b c)
end aux_sym_3711

structure AuxNs405 (𝓛 : aux_sym_4874) (x : ℕ) where
  good : (zmodDef 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  aux_sym_8509 : (zmodDef 𝓛.T → Fin 𝓛.k₀ → F) → aux_sym_3711 𝓛
  ok : ∀ κ, good κ → (aux_sym_8509 κ).AuxNs149
  fn : aux_sym_6047 (x * 2 ^ 𝓛.T) fun (κ : zmodDef 𝓛.T × Fin 𝓛.k₀ → F) (y : zmodDef 𝓛.T × Option _) =>
    aux_sym_294 (good fun g k => κ (g, k)) * y.2.elim 1 ((aux_sym_8509 fun g k => κ (g, k)).aux_decl_451 y.1)

def AuxNs405.aux_sym_198 {𝓛 : aux_sym_4874} {x : ℕ} (P : AuxNs405 𝓛 x) (w : zmodDef 𝓛.T × Fin 𝓛.aux_sym_4055 → aux_sym_7815 (𝓛.l + 1))
    (aux_sym_9224 : Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) → (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) → (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) → aux_sym_7418)
    (xl aux_sym_9032 : 𝓛.aux_sym_4990) : aux_sym_7418 :=
  aux_sym_215 𝓛.aux_sym_10196 (fun (γ : 𝓛.aux_sym_1905) x s => aux_sym_294 (P.good fun g k => γ g (.inl k)) *
      ((P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_12734 γ w * (P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_8937 0 γ x s))
    (fun γ x s => (P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_8937 1 γ x s)
    (fun c z => aux_sym_9224 c ((P.aux_sym_8509 fun g k => z.1 g (.inl k)).aux_sym_3836 c z)) xl aux_sym_9032

end
end aux_sym_4249.AuxNs385
