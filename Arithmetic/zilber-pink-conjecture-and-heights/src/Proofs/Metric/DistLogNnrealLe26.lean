module
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureLogFinsetEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {Γ Δ : Type}

theorem log_card_le_of_finset_lem_29 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (aux_sym_352 Z Z') - H Z' ≤ Real.binEntropy (aux_sym_297 fun o => Z o ≠ f (Z' o)) +
      (aux_sym_297 fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := AuxNs325.aux_lem_6477 aux_sym_5944 hZ'
  have hp := aux_sym_1069.aux_lem_10205 hI hI'
  have hpr : (aux_sym_297 fun o => Z o ≠ f (Z' o)) = aux_sym_10343.aux_sym_297 fun x => Z (aux_sym_383 I x) ≠ f (Z' (aux_sym_383 I x)) :=
    aux_sym_1069.aux_sym_4601 hp (fun q => q.1 ≠ f q.2)
  rw [aux_sym_1069.eq_of_finset_lem_220 hp, aux_sym_1069.eq_of_finset_lem_220 hI', hpr]
  exact aux_sym_10343.log_card_le_of_finset_lem_7 (fun x => Z (aux_sym_383 I x)) (fun x => Z' (aux_sym_383 I x)) f s (fun x => hs _)

theorem aux_eq_lem_11740 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hZ' : Loc Z') : H (aux_sym_352 Z Z') = H (aux_sym_352 Z' Z) := by
  have h₁ : Loc (aux_sym_352 Z Z') := AuxNs325.aux_sym_9630 aux_sym_5944 hZ' Prod.mk
  have h₂ : Loc (aux_sym_352 Z' Z) := AuxNs325.aux_sym_9630 hZ' aux_sym_5944 Prod.mk
  refine le_antisymm (aux_le_lem_9674 h₂ ?_) (aux_le_lem_9674 h₁ ?_)
  · intro o o' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem log_le_lem_392 {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have aux_sym_7333 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem le_of_log_finset_lem {X : aux_sym_1797 → Γ} {X' : aux_sym_1797 → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (h_step_13602 : 0 ≤ τ) (hπ : (aux_sym_297 fun o => X o ≠ φ (X' o)) ≤ τ)
    (aux_sym_5417 : Real.log t.card ≤ h) : H (aux_sym_352 X X') - H X' ≤ aux_sym_406 τ h ^ 2 := by
  have hF := log_card_le_of_finset_lem_29 hX hX' φ t ht
  have aux_sym_5293 : 0 ≤ aux_sym_297 fun o => X o ≠ φ (X' o) := AuxNs325.aux_sym_9130 _
  have h_step_13317 : (aux_sym_297 fun o => X o ≠ φ (X' o)) ≤ 1 := AuxNs325.aux_sym_607 _
  have hb : Real.binEntropy (aux_sym_297 fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (aux_le_lem_4596 aux_sym_5293 h_step_13317).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have h_step_41578 : aux_sym_1797 := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht h_step_41578⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (aux_sym_297 fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ aux_sym_5417 hcard h_step_13602
  have hk : aux_sym_406 τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold aux_sym_406
    have : 0 ≤ τ * h := mul_nonneg h_step_13602 (hcard.trans aux_sym_5417)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem dist_le_of_log_finset_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (h_step_13602 : 0 ≤ τ) (hf : (aux_sym_297 fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (aux_sym_297 fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ 2 * aux_sym_406 τ h := by
  have h1 := le_of_log_finset_lem aux_sym_5944 hZ' f s hs h_step_13602 hf hh
  have h2 := le_of_log_finset_lem hZ' aux_sym_5944 g s' hs' h_step_13602 hg hh'
  rw [← aux_eq_lem_11740 aux_sym_5944 hZ'] at h2
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ h := Real.sqrt_nonneg _
  have e1 : √(H (aux_sym_352 Z Z') - H Z') ≤ aux_sym_406 τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq aux_sym_6142)
  have e2 : √(H (aux_sym_352 Z Z') - H Z) ≤ aux_sym_406 τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq aux_sym_6142)
  have hd := dist_le_lem_249 (W := W) aux_sym_5944 hZ'
  linarith

end aux_sym_9833
