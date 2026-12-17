module

public import Proofs.Finset.FinsetCardOptionIff2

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

def aux_sym_4874.aux_sym_133 (𝓛 : aux_sym_4874) (w : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) → aux_sym_7815 (𝓛.l + 1))
    (y : zmodDef 𝓛.T × Fin 𝓛.aux_sym_9152 → aux_sym_7815 (𝓛.l + 1)) (n : 𝓛.AuxStruct196) : aux_sym_7815 (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma aux_eq_lem_16495 (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} (p : aux_sym_3711 𝓛) (w : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) → aux_sym_7815 (𝓛.l + 1))
  (y : zmodDef 𝓛.T × Fin 𝓛.aux_sym_9152 → aux_sym_7815 (𝓛.l + 1))

def auxDef_12911 (j : zmodDef (𝓛.l + 1)) : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) → F :=
  aux_sym_864 (fun _ => 1) (𝓛.ψ p.aux_sym_110) fun o => w (o.1, .inl o.2) j
def aux_sym_238 (s : F) : 𝓛.aux_sym_4990 := fun g k => p.auxDef_12911 w (Fin.cons s k.2) (g, .inl k.1)
def aux_sym_5047 (g : zmodDef 𝓛.T) (k : 𝓛.auxDef_12035 × zmodDef (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.auxDef_12911 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def aux_sym_3054 (j : 𝓛.aux_sym_2924) : 𝓛.aux_sym_1456 → F := Sum.elim (p.aux_sym_2767 j) fun s => (p.src j s.1).elim 0 (𝓛.aux_sym_133 w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.aux_sym_1905}

lemma aux_eq_lem_15796 (hψ : p.AuxNs835) (j : zmodDef (𝓛.l + 1)) (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) :
    p.auxDef_12911 w j (𝓛.ψ p.aux_sym_110 o) = w (o.1, .inl o.2) j := aux_eq_lem_6067 hψ.inj _ o

lemma aux_eq_lem_2018 (hψ : p.AuxNs835) (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k)
    (sl : (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) {g : zmodDef 𝓛.T} {i : 𝓛.aux_sym_8743} {n : 𝓛.AuxStruct196}
    (hi : p.aux_sym_259 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.aux_sym_3743 (p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1) g) sl i = 𝓛.aux_sym_133 w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (aux_iff_lem_1818 hψ).1 hi
    have h := aux_eq_lem_16495 (j 0) fun s => p.auxDef_12911 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ aux_eq_lem_15796 hψ j o))
    simp only [aux_sym_4874.aux_sym_3743, aux_sym_3836, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (aux_iff_lem_233 hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [aux_sym_5047, Sum.elim_inl, ← ho]
    exact aux_eq_lem_15796 hψ j o
  · obtain ⟨-, rfl⟩ := aux_iff_lem_1118.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma aux_eq_lem_3848 (hp : p.AuxNs149) (hψ : p.AuxNs835) (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k)
    (sl : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) {x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F}
    (hx : x = p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1)) :
    auxDef_5452 (fun g (k : 𝓛.aux_sym_8743 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ zmodDef (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.aux_sym_3743 (x g) (sl g) k.1)) =
    aux_sym_294 (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.aux_sym_133 w y n) := by
  subst hx
  rw [auxDef_5452, @aux_lem_780 Val.aux_sym_209]
  refine aux_eq_lem_4920 ((iff_of_option_lem_7 (fun i : zmodDef 𝓛.T × 𝓛.aux_sym_8743 => p.aux_sym_259 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.aux_sym_293
    𝓛.aux_injective_lem_237 (𝓛.aux_sym_133 w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => aux_eq_lem_15312 hp hψ i k) (fun i n => aux_iff_lem_1039 hp hψ i)
    fun i n hi li => aux_eq_lem_2018 hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.aux_sym_259 c i.1 i.2 = none <;> simp [aux_sym_3836, aux_sym_6388, h]
  · simp [aux_sym_3836, aux_sym_6388, hi]
  · funext k; simp [aux_sym_3836, aux_sym_6388, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma aux_sym_7823 (hp : p.AuxNs149) (hψ : p.AuxNs835) (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k)
    (Φ : (zmodDef 𝓛.T → 𝓛.aux_sym_5425 × 𝓛.aux_sym_1456 → F) → aux_sym_7418) :
    𝓛.aux_decl_164 Φ (p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1)) =
      Φ fun g k => p.aux_sym_3054 w y (g, c, k.1) k.2 := by
  let h_step_15011 : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.aux_sym_133 w y) k.2
  have aux_sym_8119 : ∀ sl : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F,
      ((∀ g s j, p.aux_sym_6388 c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.aux_sym_133 w y n) ↔ sl = h_step_15011 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [h_step_15011, hs]
      · exact h0 g s j (by simp [aux_sym_6388, aux_eq_lem_4143, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [h_step_15011, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [h_step_15011, hs]; rfl
      · simp [aux_sym_6388, aux_eq_lem_4143, hs] at h
  unfold aux_sym_4874.aux_decl_164
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_eq_lem_921 h_step_15011 fun sl => Φ fun g k =>
    k.2.elim (p.aux_sym_2767 (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [aux_eq_lem_3848 hp hψ hγ sl rfl, ← mul_assoc, aux_eq_lem_2442, ← aux_eq_lem_4920 (aux_sym_8119 sl)]
  rfl
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
