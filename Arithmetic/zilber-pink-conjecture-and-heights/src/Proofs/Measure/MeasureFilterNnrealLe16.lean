module

public import Proofs.Measure.MeasureCoprimeTendstoEq
public import Proofs.Measure.MeasureEventuallyFilterLe61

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
  unfold AuxNs5395 aux_sym_5482; linarith [hz (S.aux_decl_224 T), h.aux_le_lem_3458]

theorem AuxNs458.aux_lem_213 (hz : S.aux_decl_135.Top (P₀ R) z) (h : S.AuxNs458 z T) (h' : S.AuxNs458 z T') :
    S.AuxNs458 z (T ⊔ T') ∧ S.AuxNs458 z (T ⊓ T') ∧ S.aux_decl_345 T T' = 0 := by
  have hs := h.1.aux_le_lem_8233 h'.1 z
  have h₁ := (h.1.aux_decl_213 h'.1).aux_le_lem_10441 hz
  have h₂ := (h.1.aux_decl_208 h'.1).aux_le_lem_10441 hz
  have h₃ := h.1.aux_le_lem_4095 h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.aux_decl_213 h'.1, by linarith⟩, ⟨h.1.aux_decl_208 h'.1, by linarith⟩, by linarith⟩

theorem aux_iff_lem_1326 (e : S.aux_decl_135.ν (P₀ R) w = S.aux_decl_135.ν (P₀ R) w') :
    S.AuxNs458 w T ↔ S.AuxNs458 w' T := by
  unfold AuxNs458 AuxNs5395 aux_sym_5482; rw [e]

theorem aux_le_lem_7139 (hw : S.aux_decl_135.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ AuxNs4291.aux_sym_6129 w Θ)
    (r : S.aux_decl_135.AuxNs465 (P₀ R) w Θ) (r' : S.aux_decl_135.AuxNs465 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.AuxNs458 w' T) (h' : S.AuxNs458 w T') {c₀ c₁ : ℝ} (lo : S.aux_sym_205 T ≤ (S.aux_sym_240 Θ).step c₀)
    (hi' : (S.aux_sym_205 T ⊔ S.aux_sym_205 T') ⊓ (S.aux_sym_240 Θ).step c₁ ≤ S.aux_sym_205 T') :
    S.aux_decl_345 T T' ≤ (c₁ - c₀) * rel (S.aux_sym_205 T) (S.aux_sym_205 T') := by
  obtain ⟨h_step_6258, h_step_32633⟩ := aux_eq_lem_10881 (R := R)
  have up : ∀ {V : S.AuxNs4330}, S.aux_sym_2464 V → S.AuxNs5395 (w ⊞ Θ) V ≤ AuxNs4291.aux_sym_6129 (S.aux_decl_224 V) Θ := fun {V} hV => by
    unfold AuxNs5395 aux_sym_5482; linarith [AuxStruct239.Top.aux_decl_293 h_step_6258 h_step_32633 hw hD hi (S.aux_decl_224 V), hV.aux_le_lem_3458]
  have aux_sym_9054 : ∀ {z V}, S.AuxNs458 z V → S.aux_decl_135.AuxNs465 (P₀ R) z Θ →
      AuxNs4291.aux_sym_6129 (S.aux_decl_224 V) Θ ≤ S.AuxNs5395 (z ⊞ Θ) V := fun {z V} hV aux_sym_8374 => by
    have := hV.2; unfold AuxNs5395 aux_sym_5482 at this ⊢; linarith [aux_sym_8374 (S.aux_decl_224 V)]
  have h_step_48776 := aux_sym_9054 h r'
  rw [e, h.1.aux_eq_lem_13293] at h_step_48776
  have h_step_46544 := aux_sym_9054 h' r
  rw [h'.1.aux_eq_lem_13293] at h_step_46544
  have us := up (h.1.aux_decl_213 h'.1)
  rw [(h.1.aux_decl_213 h'.1).aux_eq_lem_13293, S.aux_sym_7061] at us
  have aux_sym_6996 := up (h.1.aux_decl_208 h'.1)
  rw [(h.1.aux_decl_208 h'.1).aux_eq_lem_13293, S.aux_sym_4040] at aux_sym_6996
  have a₁ := aux_sym_6440.aux_le_lem_5400 (le_sup_right : S.aux_sym_205 T' ≤ S.aux_sym_205 T ⊔ S.aux_sym_205 T') hi'
  have a₀ : c₀ * rel (S.aux_sym_205 T) (S.aux_sym_205 T') ≤ _ - _ := aux_sym_6440.aux_le_lem_8477 inf_le_left lo
  have := AuxStruct315.aux_sym_4634 (S.aux_sym_205 T) (S.aux_sym_205 T')
  rw [show val (S.aux_sym_205 T ⊔ S.aux_sym_205 T') - val (S.aux_sym_205 T') = rel (S.aux_sym_205 T) (S.aux_sym_205 T') by
    unfold rel; linarith] at a₁
  linarith [h.1.aux_le_lem_8233 h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.aux_sym_205 T) (S.aux_sym_205 T'))]

theorem aux_sym_8576 (hw : S.aux_decl_135.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ AuxNs4291.aux_sym_6129 w Θ)
    (r : S.aux_decl_135.AuxNs465 (P₀ R) w Θ) (r' : S.aux_decl_135.AuxNs465 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.AuxNs458 w' T) (h' : S.AuxNs458 w T') {c₀ c₁ : ℝ} (lo : S.aux_sym_205 T ≤ (S.aux_sym_240 Θ).step c₀)
    (hi' : (S.aux_sym_205 T ⊔ S.aux_sym_205 T') ⊓ (S.aux_sym_240 Θ).step c₁ ≤ S.aux_sym_205 T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))) :
    (∑ f, (aux_sym_360.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.aux_sym_205 T) (S.aux_sym_205 T') ≤
      ∑ f, S.aux_sym_272 (u f) (g f) T T' := by
  have h₂ := h.1.sum_le_lem_147 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [aux_le_lem_7139 hw hD hi r r' e h h' lo hi']

end AuxStruct10
end aux_sym_4249.AuxNs1028
