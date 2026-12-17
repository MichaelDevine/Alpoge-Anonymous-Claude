module

public import Proofs.Metric.ZmodPrimeDist30
public import Proofs.Measure.MeasureZmodFilterLe30

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5055

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

def aux_decl_456 (m q₁ : ℕ) (f : ZMod m) (q : Fin (q₁ / m)) : ZMod q₁ := ((f.val + m * (q : ℕ) : ℕ) : ZMod q₁)

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem log_le_lem_513 {S : ℝ} (X : Fin (r + 1) × ν → aux_sym_1797 → D → ZMod q₁) {T : aux_sym_1797 → Θ}
    (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T)) (hH : H (aux_sym_352 (fun o x => X x o) T) ≤ S ^ 2) :
    Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2 := by
  rw [← hU.H]
  exact hH

theorem zmod_log_le_lem_21 {S : ℝ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hpq : p ^ n ≤ q₁)
    (X : Fin (r + 1) × ν → aux_sym_1797 → D → ZMod q₁) {T : aux_sym_1797 → Θ}
    (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T)) (hH : H (aux_sym_352 (fun o x => X x o) T) ≤ S ^ 2)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    Real.log (Fintype.card ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n))) ≤ S ^ 2 := by
  have hX : AuxNs2909 fun o x => X x o := AuxNs2909.aux_decl_90 hU
  have h_step_37984 : H (fun o x => X x o) ≤ S ^ 2 :=
    (aux_le_lem_9674 hU.1 fun ω ω' h => congrArg Prod.fst h).trans hH
  rw [hX.H] at h_step_37984
  refine le_trans (Real.log_le_log (by exact_mod_cast Fintype.card_pos) ?_) h_step_37984
  have hR : Fintype.card (Λ → ZMod (p ^ n)) = Fintype.card (D → ZMod (p ^ n)) := (Fintype.card_congr R).symm
  have e1 : Fintype.card ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) =
      Fintype.card (Λ → ZMod (p ^ n)) ^ Fintype.card (Fin (r + 1) × ν) := by
    simp only [Fintype.card_fun, Fintype.card_prod]
    ring
  have e2 : Fintype.card (Fin (r + 1) × ν → D → ZMod q₁) =
      Fintype.card (D → ZMod q₁) ^ Fintype.card (Fin (r + 1) × ν) := by rw [Fintype.card_fun]
  have hle : Fintype.card (D → ZMod (p ^ n)) ≤ Fintype.card (D → ZMod q₁) := by
    simp only [Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_left hpq _
  rw [e1, e2, hR]
  exact_mod_cast Nat.pow_le_pow_left hle _

theorem le_of_zmod_lem_4 {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → aux_sym_1797 → D → ZMod q₁) {T : aux_sym_1797 → Θ} (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T))
    (hH : H (aux_sym_352 (fun o x => X x o) T) ≤ S ^ 2) (F₀ : Fin (r + 1) × ν → aux_sym_1797 → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → aux_sym_1797 → D → Fin (q₁ / p ^ n))
    (h_step_7463 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, aux_sym_297 (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁) :
    aux_sym_297 (fun o => ∃ x j, X x o j ≠ aux_decl_456 (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set P : (Fin (r + 1) × ν) × D → aux_sym_1797 → Prop := fun y o => (((X y.1 o y.2).val : ℕ) : ℤ) ≠
    (((F₀ y.1 o y.2).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q y.1 o y.2 : ℕ) : ℤ) with hP
  have aux_sym_2439 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  set c : ℝ := ((p ^ n : ℕ) : ℝ) / q₁ with hc
  have hunion : ∀ s : Finset ((Fin (r + 1) × ν) × D), aux_sym_297 (fun o => ∃ y ∈ s, P y o) ≤ s.card * c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AuxNs1721.aux_eq_zero_lem_490]
    | insert a s ha ih =>
      have h1 := AuxNs1721.aux_le_lem_3054 (hX a.1 a.2) ih
      refine le_trans (AuxNs1721.aux_le_lem_3747 fun o ho => ?_) (h1.trans (le_of_eq ?_))
      · obtain ⟨y, hy, h_step_33559⟩ := ho
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact Or.inl h_step_33559
        · exact Or.inr ⟨y, hy', h_step_33559⟩
      · rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
  have hsub := AuxNs1721.aux_le_lem_3747 (A := fun o => ∃ x j, X x o j ≠ aux_decl_456 (p ^ n) q₁ (F₀ x o j) (Q x o j))
    (B := fun o => ∃ y ∈ (Finset.univ : Finset ((Fin (r + 1) × ν) × D)), P y o) fun o ho => by
      obtain ⟨x, j, h⟩ := ho
      refine ⟨(x, j), Finset.mem_univ _, fun he => h ?_⟩
      have hn : (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by exact_mod_cast he
      rw [aux_decl_456, ← hn, ZMod.natCast_zmod_val]
  refine (hsub.trans (hunion _)).trans ?_
  have hX' : AuxNs2909 fun o x => X x o := AuxNs2909.aux_decl_90 hU
  have h_step_37984 : H (fun o x => X x o) ≤ S ^ 2 :=
    (aux_le_lem_9674 hU.1 fun ω ω' h => congrArg Prod.fst h).trans hH
  rw [hX'.H] at h_step_37984
  have h_step_40155 : (Fintype.card (Fin (r + 1) × ν → D → ZMod q₁) : ℝ) =
      (q₁ : ℝ) ^ (Fintype.card (Fin (r + 1) × ν) * Fintype.card D) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring_nf
  rw [h_step_40155, Real.log_pow] at h_step_37984
  have h_step_928 : S ^ 80 ≤ (q₁ : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have : (0 : ℝ) ≤ S ^ 80 := by positivity
    nlinarith
  have h_step_7959 : (1 : ℝ) ≤ Real.log q₁ := by
    rw [Real.le_log_iff_exp_le aux_sym_2439]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have : (3 : ℝ) ≤ S ^ 80 := by
      have : S ≤ S ^ 80 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    linarith
  have hK : ((Fintype.card ((Fin (r + 1) × ν) × D) : ℕ) : ℝ) ≤ S ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    have h0 : (0 : ℝ) ≤ (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by positivity
    push_cast at h_step_37984
    nlinarith
  have h_step_13127 : c ≤ (S ^ 80)⁻¹ := by
    rw [hc, div_le_iff₀ aux_sym_2439]
    have h80 : (0 : ℝ) < S ^ 80 := by positivity
    rw [← div_eq_inv_mul, le_div_iff₀ h80]
    push_cast
    nlinarith
  have h_step_45376 : S ^ (-78 : ℝ) = S ^ 2 * (S ^ 80)⁻¹ := by
    rw [show (-78 : ℝ) = 2 + (-80) by norm_num, Real.rpow_add hS0, Real.rpow_neg hS0.le]
    norm_num
  rw [Finset.card_univ, h_step_45376]
  have hc0 : 0 ≤ c := by positivity
  exact mul_le_mul hK h_step_13127 hc0 (by positivity)

end aux_sym_10207.AuxNs214.AuxNs5055
