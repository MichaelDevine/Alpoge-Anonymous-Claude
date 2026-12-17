module

public import Proofs.Measure.MeasureAlgHomZmod6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs4032
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020 aux_sym_1256 Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section AuxNs2909
variable {R : Type} [CommRing R] [Fintype R] {E : σ → aux_sym_1797 → R}

theorem aux_lem_15142 (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    AuxNs2909 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have h_step_39214 : γ ≠ α := aux_sym_8036.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (↑u * x α + χ * x γ)
      invFun := fun y => update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, h_step_39214]
      right_inv := fun y => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, h_step_39214] }
  convert hE.comp (aux_lem_18682 sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

theorem aux_lem_21941 (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ) : AuxNs2909 fun ω => (E α ω, E γ ω) := by
  exact hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨fun δ => if δ = α then x.1 else x.2, Prod.ext (by simp) (by simp [aux_sym_8036.symm])⟩)
end AuxNs2909

section AuxNs1836
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem aux_lem_477 {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * zmodDef_112 β = zmodDef_112 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  unfold zmodDef_112 at h
  have aux_sym_3024 : ((β.val * s.val : ℕ) : ZMod p) = ((χ.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val s, mul_comm]; exact h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 aux_sym_3024)
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  have hk' := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at hk'
  linear_combination hk'

theorem zmod_eq_lem_255 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (zmodDef_112 χ).val + p * χ' := by
  refine ⟨((χ.val / p : ℕ) : ZMod (p ^ n)), ?_⟩
  rw [zmodDef_112, ZMod.val_natCast, one_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val χ, ← Nat.mod_add_div χ.val p]
  push_cast; ring

theorem zmod_lem_49 {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  have aux_sym_7175 : ¬ (p : ℤ) ∣ (t.val : ℤ) - s.val := fun d => h <| Eq.symm <| sub_eq_zero.1 <| by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d
  have hcop : IsCoprime ((p : ℤ) ^ n) ((t.val : ℤ) - s.val) := ((Irreducible.coprime_iff_not_dvd hirr).2 aux_sym_7175).pow_left
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by rwa [Nat.cast_pow])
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
  unfold aux_sym_215 auxDef_618
  simp only [one_mul]

theorem zmod_eq_lem_262 (aux_sym_8036 : α ≠ γ) (s t : ZMod p) : aux_sym_243 E α γ s t = update (aux_sym_215 E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * aux_sym_215 E α γ s γ ω + 1 * aux_sym_215 E α γ s α ω := by
  unfold aux_sym_243; congr 1; ext ω
  simp only [aux_sym_215, auxDef_618, update_self, update_of_ne aux_sym_8036.symm]
  ring

theorem eq_of_zmod_lem_108 (aux_sym_8036 : α ≠ γ) (s t : ZMod p) : aux_sym_243 E α γ t s ∘ Equiv.swap α γ = aux_sym_243 E α γ s t := by
  funext δ
  by_cases hα : δ = α
  · subst hα; simp [aux_sym_243, aux_sym_215, update_of_ne aux_sym_8036]
  by_cases hγ : δ = γ
  · subst hγ; simp [aux_sym_243, aux_sym_215, update_of_ne aux_sym_8036]
  simp [aux_sym_243, aux_sym_215, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ)
include hE aux_sym_8036

omit [Fact p.Prime] in
theorem aux_lem_14401 (s : ZMod p) : AuxNs2909 fun ω δ => aux_sym_215 E α γ s δ ω := by
  rw [aux_sym_5264 (E := E) s]; exact aux_lem_15142 hE aux_sym_8036 isUnit_one _

theorem aux_lem_26407 {s t : ZMod p} (h : s ≠ t) : AuxNs2909 fun ω δ => aux_sym_243 E α γ s t δ ω := by
  rw [zmod_eq_lem_262 (E := E) aux_sym_8036 s t]; exact aux_lem_15142 (aux_lem_14401 hE aux_sym_8036 s) aux_sym_8036.symm (zmod_lem_49 h) _

variable {W : aux_sym_1256.zmodPrimeDef_17 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem eq_of_zmod_lem_172 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, aux_sym_5807 (fun j => w (α, l, j)) m ≤ aux_sym_5807 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  rcases hβ with ⟨u, rfl⟩
  simpa using 𝒥.aux_sym_4519 E w α γ u χ 0 aux_sym_8036 hE h

theorem eq_of_zmod_lem_375 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, aux_sym_5807 (fun j => w (α, l, j)) (m + 1) ≤ aux_sym_5807 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (aux_sym_215 E α γ s) w := by
  rcases hβ with ⟨u, rfl⟩
  have key := 𝒥.aux_sym_4519 (aux_sym_215 E α γ s) w α γ u χ' 1 aux_sym_8036 (aux_lem_14401 hE aux_sym_8036 s) h
  rw [← key, aux_sym_215, update_idem]
  congr 2; ext ω
  rw [hs]; simp only [auxDef_618, update_self, update_of_ne aux_sym_8036.symm, Fin.val_one, pow_one]; ring

theorem eq_of_zmod_lem_101 (s : ZMod p) (h : ∀ l m, aux_sym_5807 (fun j => w (α, l, j)) m ≤ aux_sym_5807 (fun j => w (γ, l, j)) m) :
    𝒥.comb (aux_sym_215 E α γ s) w = 𝒥.comb E w := by
  have := eq_of_zmod_lem_172 hE aux_sym_8036 𝒥 isUnit_one (s.val : ZMod (p ^ n)) h
  rwa [← aux_sym_5264] at this

theorem eq_of_zmod_lem_93 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, aux_sym_5807 (fun j => w (γ, l, j)) m ≤ aux_sym_5807 (fun j => w (α, l, j)) m) :
    𝒥.comb (aux_sym_215 E α γ s) w = 𝒥.comb (aux_sym_243 E α γ s t) w := by
  rw [zmod_eq_lem_262 aux_sym_8036]; exact (eq_of_zmod_lem_172 (aux_lem_14401 hE aux_sym_8036 s) aux_sym_8036.symm 𝒥 (zmod_lem_49 hst) 1 h).symm

theorem eq_of_zmod_lem_31 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, aux_sym_5807 (fun j => w (γ, l, j)) m ≤ aux_sym_5807 (fun j => w (α, l, j)) m) :
    𝒥.comb (aux_sym_215 E α γ t) w = 𝒥.comb (aux_sym_243 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  have hsub := 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (aux_lem_26407 hE aux_sym_8036 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
  rw [eq_of_zmod_lem_93 hE aux_sym_8036 𝒥 hst.symm h, hsub]; simp only [Equiv.coe_toEmbedding]; rw [eq_of_zmod_lem_108 aux_sym_8036 s t]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs4032
