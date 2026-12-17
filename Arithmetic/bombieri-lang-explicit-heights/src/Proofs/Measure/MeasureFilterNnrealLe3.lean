module

public import Proofs.Measure.MeasurePrimeCoprimeEq
public import Proofs.Measure.MeasureEventuallyFilterLe20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}
variable {w w' Θ : S.X}

theorem aux_sym_2464.aux_le_lem_10441 (h : S.aux_sym_2464 T) (hz : S.aux_decl_135.Top (P₀ R) z) : S.AuxNs5395 z T ≤ 0 := by
  have h₁ : S.aux_sym_5482 (S.aux_decl_224 T) z ≤ S.D (S.aux_decl_224 T) := hz _
  have h₂ := h.aux_le_lem_3458
  rw [AuxNs5395]
  linarith

theorem AuxNs458.aux_lem_213 (hz : S.aux_decl_135.Top (P₀ R) z) (h : S.AuxNs458 z T) (h' : S.AuxNs458 z T') :
    S.AuxNs458 z (T ⊔ T') ∧ S.AuxNs458 z (T ⊓ T') ∧ S.aux_decl_345 T T' = 0 := by
  have h₁ := h.1.aux_le_lem_8233 h'.1 z
  have h₂ := (h.1.aux_decl_213 h'.1).aux_le_lem_10441 hz
  have h₃ := (h.1.aux_decl_208 h'.1).aux_le_lem_10441 hz
  have h₄ := h.1.aux_le_lem_4095 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.aux_decl_213 h'.1, by linarith⟩, ⟨h.1.aux_decl_208 h'.1, by linarith⟩, by linarith⟩

theorem aux_iff_lem_1326 (e : S.aux_decl_135.ν (P₀ R) w = S.aux_decl_135.ν (P₀ R) w') : S.AuxNs458 w T ↔ S.AuxNs458 w' T := by
  unfold AuxNs458 AuxNs5395 aux_sym_5482
  rw [e]

theorem aux_le_lem_7139 (hw : S.aux_decl_135.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ AuxNs4291.aux_sym_6129 w Θ)
    (r : S.aux_decl_135.AuxNs465 (P₀ R) w Θ) (r' : S.aux_decl_135.AuxNs465 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.AuxNs458 w' T)
    (h' : S.AuxNs458 w T') {c₀ c₁ : ℝ} (lo : S.aux_sym_205 T ≤ (S.aux_sym_240 Θ).step c₀)
    (hi' : (S.aux_sym_205 T ⊔ S.aux_sym_205 T') ⊓ (S.aux_sym_240 Θ).step c₁ ≤ S.aux_sym_205 T') :
    S.aux_decl_345 T T' ≤ (c₁ - c₀) * rel (S.aux_sym_205 T) (S.aux_sym_205 T') := by
  have up : ∀ {V : S.AuxNs4330}, S.aux_sym_2464 V → S.AuxNs5395 (w ⊞ Θ) V ≤ aux_sym_10020.aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.aux_sym_205 V)) (S.aux_sym_240 Θ) := fun {V} hV => by
    have h₁ : S.aux_sym_5482 (S.aux_decl_224 V) (w ⊞ Θ) ≤ S.D (S.aux_decl_224 V) + AuxNs4291.aux_sym_6129 (S.aux_decl_224 V) Θ :=
      hw.aux_decl_293 aux_eq_lem_10881.1 aux_eq_lem_10881.2 hD hi (S.aux_decl_224 V)
    have h₂ := hV.aux_le_lem_3458
    rw [AuxNs5395, ← hV.aux_eq_lem_13293]
    linarith
  have low : ∀ {v : S.X} {V : S.AuxNs4330}, S.aux_decl_135.AuxNs465 (P₀ R) v Θ → S.AuxNs458 v V →
      aux_sym_10020.aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.aux_sym_205 V)) (S.aux_sym_240 Θ) ≤ S.AuxNs5395 (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.aux_sym_5482 (S.aux_decl_224 V) v + AuxNs4291.aux_sym_6129 (S.aux_decl_224 V) Θ ≤ S.aux_sym_5482 (S.aux_decl_224 V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [AuxNs5395] at h₂ ⊢
    rw [← hV.1.aux_eq_lem_13293]
    linarith
  have h₁ := h.1.aux_le_lem_8233 h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.aux_decl_213 h'.1)
  have h₃ := up (h.1.aux_decl_208 h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := aux_sym_6440.aux_le_lem_5400 le_sup_right hi'
  have h₇ := aux_sym_6440.aux_le_lem_8477 (inf_le_left (b := S.aux_sym_205 T')) lo
  rw [e] at h₄
  rw [aux_sym_7061] at h₂
  rw [aux_sym_4040] at h₃
  rw [← aux_eq_lem_12754] at h₆
  rw [← rel] at h₇
  linarith

theorem aux_sym_8576 (hw : S.aux_decl_135.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ AuxNs4291.aux_sym_6129 w Θ)
    (r : S.aux_decl_135.AuxNs465 (P₀ R) w Θ) (r' : S.aux_decl_135.AuxNs465 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.AuxNs458 w' T)
    (h' : S.AuxNs458 w T') {c₀ c₁ : ℝ} (lo : S.aux_sym_205 T ≤ (S.aux_sym_240 Θ).step c₀)
    (hi' : (S.aux_sym_205 T ⊔ S.aux_sym_205 T') ⊓ (S.aux_sym_240 Θ).step c₁ ≤ S.aux_sym_205 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))) :
    (∑ f, (aux_sym_360.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.aux_sym_205 T) (S.aux_sym_205 T') ≤ ∑ f, S.aux_sym_272 (u f) (g f) T T' := by
  have h₁ := aux_le_lem_7139 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.sum_le_lem_147 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end AuxStruct10
end aux_sym_4249.AuxNs1028
