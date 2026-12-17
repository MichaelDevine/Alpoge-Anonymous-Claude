module
public import Proofs.Finset.FinsetCardOptionIff6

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
    p.auxDef_12911 w j (𝓛.ψ p.aux_sym_110 o) = w (o.1, .inl o.2) j :=
  aux_eq_lem_6067 hψ.inj _ o

lemma aux_eq_lem_2018 (hψ : p.AuxNs835) (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k)
    (sl : (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) {g : zmodDef 𝓛.T} {i : 𝓛.aux_sym_8743} {n : 𝓛.AuxStruct196}
    (hi : p.aux_sym_259 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.aux_sym_3743 (p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1) g) sl i = 𝓛.aux_sym_133 w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (aux_iff_lem_1818 hψ).1 hi
    funext j
    have e : ∀ s, p.auxDef_12911 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, aux_eq_lem_15796 hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @aux_sym_5877 Val.aux_sym_209 (j 0) with h | h <;> simp [aux_sym_4874.aux_sym_3743, aux_sym_3711.aux_sym_3836, aux_sym_4874.aux_sym_10196, aux_sym_238, aux_sym_4874.aux_sym_133, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (aux_iff_lem_233 hψ).1 hi
    funext j
    simp [aux_sym_4874.aux_sym_3743, aux_sym_3711.aux_sym_3836, hγ, aux_sym_5047, aux_sym_4874.aux_sym_133, ← ho, aux_eq_lem_15796 hψ]
  · obtain ⟨-, rfl⟩ := aux_iff_lem_1118.1 hi
    funext j
    rcases u with u | a <;> simp [aux_sym_4874.aux_sym_3743, aux_sym_3711.aux_sym_3836, hγ, aux_sym_5047, aux_sym_4874.aux_sym_133]

lemma aux_eq_lem_3848 (hp : p.AuxNs149) (hψ : p.AuxNs835) (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k)
    (sl : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) {x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F}
    (hx : x = p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1)) :
    auxDef_5452 (fun g (k : 𝓛.aux_sym_8743 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ zmodDef (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.aux_sym_3743 (x g) (sl g) k.1)) =
    aux_sym_294 (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.aux_sym_133 w y n) := by
  subst hx
  rw [auxDef_5452, @aux_lem_780 Val.aux_sym_209]
  apply aux_eq_lem_4920
  refine (iff_of_option_lem_7 (fun i : zmodDef 𝓛.T × 𝓛.aux_sym_8743 => p.aux_sym_259 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.aux_sym_293
    𝓛.aux_injective_lem_237 (𝓛.aux_sym_133 w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.aux_sym_259 c i.1 i.2 = none <;> simp [aux_sym_3711.aux_sym_3836, aux_sym_3711.aux_sym_6388, h]
  · intro i n hn; simp [aux_sym_3711.aux_sym_3836, aux_sym_3711.aux_sym_6388, hn]
  · intro i n hn; funext k; simp [aux_sym_3711.aux_sym_3836, aux_sym_3711.aux_sym_6388, hn]
  · exact fun i k n hi hk e => aux_eq_lem_15312 hp hψ i k hi hk e
  · exact fun i n hi => aux_iff_lem_1039 hp hψ i hi
  · exact fun i n hi li => aux_eq_lem_2018 hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma aux_sym_7823 (hp : p.AuxNs149) (hψ : p.AuxNs835) (hγ : ∀ g k, γ g (.inr k) = p.aux_sym_5047 w y g k)
    (Φ : (zmodDef 𝓛.T → 𝓛.aux_sym_5425 × 𝓛.aux_sym_1456 → F) → aux_sym_7418) :
    𝓛.aux_decl_164 Φ (p.aux_sym_3836 c (γ, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 0)).1, (𝓛.aux_sym_10196 c (p.aux_sym_238 w 1)).1)) =
      Φ fun g k => p.aux_sym_3054 w y (g, c, k.1) k.2 := by
  set h_step_15011 : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.aux_sym_133 w y) s.2 with h_step_36621
  unfold aux_sym_4874.aux_decl_164
  calc _ = ∑ sl : zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F, aux_sym_294 (sl = h_step_15011) *
        Φ (fun g q => q.2.elim (fun k => p.aux_sym_2767 (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [aux_eq_lem_3848 hp hψ hγ sl rfl, ← mul_assoc, aux_eq_lem_2442]
        congr 1
        apply aux_eq_lem_4920
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [h_step_36621, hs] using h0 g s j (by simp [aux_sym_3711.aux_sym_3836, aux_sym_3711.aux_sym_6388, aux_eq_lem_4143, hs])
          | some n => simpa [h_step_36621, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [h_step_36621, hs]
            | some n => simp [aux_sym_3711.aux_sym_3836, aux_sym_3711.aux_sym_6388, aux_eq_lem_4143, hs] at h
          · funext j; simp [h_step_36621, hs]
    _ = _ := by rw [sum_eq_lem_921]; rfl
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
