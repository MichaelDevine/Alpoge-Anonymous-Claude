module

public import Proofs.Measure.MeasureAlgHomZmod

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_10020 aux_sym_1256 Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section AuxNs2909
variable {R : Type} [CommRing R] [Fintype R] {E : σ → aux_sym_1797 → R}

theorem aux_lem_15142 (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    AuxNs2909 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne aux_sym_8036.symm]
      right_inv := fun y => by simp [update_of_ne aux_sym_8036.symm] }
  convert hE.comp (aux_lem_18682 e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : aux_sym_1797 → R) => Z ω) E α _ δ

theorem aux_lem_21941 (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ) : AuxNs2909 fun ω => (E α ω, E γ ω) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne aux_sym_8036.symm]⟩)
end AuxNs2909

section AuxNs1836
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem aux_lem_477 {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * zmodDef_112 β = zmodDef_112 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem zmod_eq_lem_255 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (zmodDef_112 χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [zmodDef_112, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem zmod_lem_49 {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have aux_sym_7175 : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 aux_sym_7175).pow_left)
  simpa using this
end AuxNs1836

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)}

def auxDef_618 (E : σ → aux_sym_1797 → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : aux_sym_1797) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def aux_sym_215 (E : σ → aux_sym_1797 → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → aux_sym_1797 → ZMod (p ^ n) :=
  update E α (auxDef_618 E α γ s)
def aux_sym_243 (E : σ → aux_sym_1797 → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → aux_sym_1797 → ZMod (p ^ n) :=
  update (aux_sym_215 E α γ s) γ (auxDef_618 E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem aux_sym_5264 (s : ZMod p) : aux_sym_215 E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem zmod_eq_lem_262 (aux_sym_8036 : α ≠ γ) (s t : ZMod p) : aux_sym_243 E α γ s t = update (aux_sym_215 E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * aux_sym_215 E α γ s γ ω + 1 * aux_sym_215 E α γ s α ω := by
  rw [aux_sym_243]
  congr 1
  funext ω
  simp only [aux_sym_215, auxDef_618, update_self, update_of_ne aux_sym_8036.symm]
  ring

theorem eq_of_zmod_lem_108 (aux_sym_8036 : α ≠ γ) (s t : ZMod p) : aux_sym_243 E α γ t s ∘ Equiv.swap α γ = aux_sym_243 E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [aux_sym_243, aux_sym_215, update_of_ne aux_sym_8036]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [aux_sym_243, aux_sym_215, update_of_ne aux_sym_8036]
  · simp [aux_sym_243, aux_sym_215, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ)
include hE aux_sym_8036

omit [Fact p.Prime] in
theorem aux_lem_14401 (s : ZMod p) : AuxNs2909 fun ω δ => aux_sym_215 E α γ s δ ω :=
  aux_sym_5264 (E := E) s ▸ aux_lem_15142 hE aux_sym_8036 isUnit_one _

theorem aux_lem_26407 {s t : ZMod p} (h : s ≠ t) : AuxNs2909 fun ω δ => aux_sym_243 E α γ s t δ ω :=
  zmod_eq_lem_262 (E := E) aux_sym_8036 s t ▸ aux_lem_15142 (aux_lem_14401 hE aux_sym_8036 s) aux_sym_8036.symm (zmod_lem_49 h) _

variable {W : aux_sym_1256.zmodPrimeDef_17 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem eq_of_zmod_lem_172 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, aux_sym_5807 (fun j => w (α, l, j)) m ≤ aux_sym_5807 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.aux_sym_4519 E w α γ β χ 0 aux_sym_8036 hE h

theorem eq_of_zmod_lem_375 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, aux_sym_5807 (fun j => w (α, l, j)) (m + 1) ≤ aux_sym_5807 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (aux_sym_215 E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.aux_sym_4519 (aux_sym_215 E α γ s) w α γ β χ' 1 aux_sym_8036 (aux_lem_14401 hE aux_sym_8036 s) h, aux_sym_215, update_idem]
  congr 2
  funext ω
  simp only [hs, auxDef_618, update_self, update_of_ne aux_sym_8036.symm, Fin.val_one, pow_one]
  ring

theorem eq_of_zmod_lem_101 (s : ZMod p) (h : ∀ l m, aux_sym_5807 (fun j => w (α, l, j)) m ≤ aux_sym_5807 (fun j => w (γ, l, j)) m) :
    𝒥.comb (aux_sym_215 E α γ s) w = 𝒥.comb E w := by
  rw [aux_sym_5264, eq_of_zmod_lem_172 hE aux_sym_8036 𝒥 isUnit_one _ h]

theorem eq_of_zmod_lem_93 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, aux_sym_5807 (fun j => w (γ, l, j)) m ≤ aux_sym_5807 (fun j => w (α, l, j)) m) :
    𝒥.comb (aux_sym_215 E α γ s) w = 𝒥.comb (aux_sym_243 E α γ s t) w := by
  rw [zmod_eq_lem_262 aux_sym_8036, eq_of_zmod_lem_172 (aux_lem_14401 hE aux_sym_8036 s) aux_sym_8036.symm 𝒥 (zmod_lem_49 hst) _ h]

theorem eq_of_zmod_lem_31 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, aux_sym_5807 (fun j => w (γ, l, j)) m ≤ aux_sym_5807 (fun j => w (α, l, j)) m) :
    𝒥.comb (aux_sym_215 E α γ t) w = 𝒥.comb (aux_sym_243 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [eq_of_zmod_lem_93 hE aux_sym_8036 𝒥 hst.symm h, ← eq_of_zmod_lem_108 aux_sym_8036 s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (aux_lem_26407 hE aux_sym_8036 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end aux_sym_4249.AuxNs1028.AuxNs4032
