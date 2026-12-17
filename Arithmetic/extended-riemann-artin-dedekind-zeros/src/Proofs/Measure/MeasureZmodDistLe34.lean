module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Metric.DistLogNnrealLe17
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs75

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem log_card_le_lem_24 {Γ Δ : Type} [Fintype Γ] {D : aux_sym_1797 → Γ} {β : aux_sym_1797 → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (aux_sym_297 fun o => D o ≠ f (β o)) +
      (aux_sym_297 fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := log_card_le_of_finset_lem_29 hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (aux_sym_352 D β) := aux_le_lem_9674 (hD.aux_sym_352 hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem dist_le_of_zmod_nnreal_lem_28 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) {E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') :
    dist (w.aux_decl_194 P n a E) (w.aux_decl_194 P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h7
  · rw [(w.core P).aux_lem_6748.dist_eq]
    have hm := aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) ha (ϱ := 1) (fun μ _ => aux_sym_4153 0 μ) hE h_step_42058
    simpa using hm
  · rw [dist_self]; positivity

theorem dist_finset_le_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) (aux_sym_4153 : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) (h_step_42058 : AuxNs2909 fun o α => E' α o) :
    dist (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a α) (E α))
        (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have h_step_14909 : ∀ F : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a α) (F α)) =
      (w.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold aux_sym_9833.Cone.aux_decl_413
    simp only [AuxNs1686.aux_decl_194, dif_pos hP]
    exact (aux_sym_4249.aux_sym_1256.AuxNs6342.eq_of_finset_lem_145 _ _ _ _).symm
  rw [h_step_14909 E, h_step_14909 E', (w.core P).aux_lem_6748.dist_eq]
  have hm := aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_27 (w.sys P hP) ha (ϱ := 1) (fun α μ _ => aux_sym_4153 α 0 μ) hE h_step_42058
  simpa using hm

theorem le_of_zmod_log_lem_11 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : aux_sym_1797 → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (h_step_31128 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : aux_sym_297 (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * aux_sym_406 τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.aux_sym_352 hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have h_step_16722 : (aux_sym_297 fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = aux_sym_297 fun o => X o ≠ X' o :=
    aux_sym_1069.aux_eq_lem_4678 fun o => by split_ifs with h <;> simp [h]
  have h_step_17208 : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have h_step_16873 : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have h_step_46586 : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [h_step_16873, Real.log_prod fun α _ => h_step_17208 α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_step_48865 : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at h_step_46586 hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', h_step_46586] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := log_card_le_lem_33 hβ none
  rw [h_step_16722] at hF
  have hp0 := aux_sym_1069.aux_sym_9130 fun o => X o ≠ X' o
  have hb := aux_le_lem_4596 hp0 (aux_sym_1069.aux_sym_607 _)
  have hr : (aux_sym_297 fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have h_step_14704 : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (aux_sym_297 fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr h_step_48865 h_step_14704 h_step_31128
      _ = τ + 2 * (τ * S) := by ring
  have h_step_46343 : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases h_step_31128.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have aux_sym_969 : aux_sym_406 τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold aux_sym_406; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * aux_sym_406 τ S) ^ 2 = 4 * aux_sym_406 τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * aux_sym_406 τ S) ^ 2 := by
    have aux_sym_4030 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg h_step_31128 _
    have h_step_24743 : 0 ≤ τ * S := mul_nonneg h_step_31128 hS0
    rw [h4, aux_sym_969]; linarith
  calc _ ≤ √((2 * aux_sym_406 τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * aux_sym_406 τ S := Real.sqrt_sq (by unfold aux_sym_406; positivity)

end aux_sym_10207.aux_sym_7357.MeasureZmodNs75
