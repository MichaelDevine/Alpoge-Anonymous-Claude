import Proofs.General.ExpNnrealLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem aux_lem_21570 : auxDef_9211 := by
  intro aux_sym_8572 aux_sym_9129 aux_sym_8513 A d n S b C J t Q pre
  have aux_sym_4005 : AuxNs430.expDef_33 := by
    have h := aux_sym_8572.fib; unfold AuxNs430.auxDef_11036 at h; casesm* _ ∧ _; assumption
  have aux_sym_3906 : AuxNs430.AuxNs1387 := by
    have h := aux_sym_8572.fib; unfold AuxNs430.auxDef_11036 at h; casesm* _ ∧ _; assumption
  have aux_sym_10321 : AuxNs430.AuxNs3206 := by
    have h := aux_sym_8572.fib; unfold AuxNs430.auxDef_11036 at h; casesm* _ ∧ _; assumption
  have aux_sym_8747 : auxDef_6257 := by
    have h := aux_sym_8572.rep; unfold auxDef_8072 at h; casesm* _ ∧ _; assumption
  have h_step_7457 : nnrealDef_25 := by
    have h := aux_sym_8572.rep; unfold auxDef_8072 at h; casesm* _ ∧ _; assumption
  have aux_sym_5135 : auxDef_10166 := by
    have h := aux_sym_8572.aux_sym_5317; unfold auxDef_8241 at h; casesm* _ ∧ _; assumption
  have aux_sym_1263 : logFinsetSumDef_9 := by
    have h := aux_sym_8572.aux_sym_5317; unfold auxDef_8241 at h; casesm* _ ∧ _; assumption
  have h_step_27137 : AuxNs430.nnrealSumDef_7 := aux_sym_8572.aux_sym_6726
  have hpb := aux_sym_9129 S b C J t Q pre
  have h_step_39464 := aux_sym_8513 S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.fld_374
  have h_step_8187 : (1 : ℝ) ≤ Q := by linarith
  have aux_sym_4785 : 4000 ≤ t := hpb.1
  have aux_sym_799 : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.aux_sym_7269.aux_sym_1946]
  have aux_sym_6910 : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have h_step_43126 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_step_8187 (by norm_num)
      _ ≤ t := pre.fld_360
  have aux_sym_8993 : t ≤ t ^ b := le_self_pow₀ aux_sym_799 (by have := pre.aux_sym_7269.fld_723; omega)
  have aux_sym_7550 : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ h_step_8187 (by norm_num)).trans pre.fld_360
  have aux_sym_6640 : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ h_step_8187
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have aux_sym_3326 : (auxDef_14240 S b J t Q).aux_sym_5656 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have h_step_2030 : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    aux_le_lem_6292 pre.aux_sym_7269.fld_723 (one_le_pow₀ h_step_8187) h_step_43126 aux_sym_6910 hρ (Nat.cast_nonneg _)
  have h_step_5130 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine aux_le_lem_7318 (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.aux_sym_9024
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.AuxNs1526 y := hc.aux_sym_5381.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_step_24864 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_step_45128 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have h_step_41110 : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have h_step_6656 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.fld_374; omega)
  obtain ⟨F⟩ := aux_sym_4005 Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.aux_sym_662 hc.ne h_step_45128 h_step_41110 h_step_6656 hy hc.aux_sym_5339.1
  have h_step_6258 : ∀ u : ℕ, F.AuxNs149 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := h_step_24864 v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ h_step_8187 (by norm_num : 28 ≤ 200)).trans pre.fld_360).trans
      (le_self_pow₀ aux_sym_799 (by norm_num)))
  have h_step_4333 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨h_step_6656, aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))⟩
  have h_step_15063 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    h_step_27137 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.aux_sym_7269 pre.aux_sym_974 hc.ne hc.aux_sym_662.1 hy hc.aux_sym_5381.2 hsum hc.aux_sym_3428 h_step_4333
      h_step_15063 hρ hc.aux_sym_5339.2 (h_step_6258 u) (le_of_exp_lem_11 hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.aux_sym_10411; change z γ + t ^ 2 ≤ z α at this; linarith
    have := exp_le_lem_266 aux_sym_4785 hJ1 hpb.2.2.2.2 aux_sym_7550 hx
    linarith
  refine ⟨fun u => F.aux_sym_347 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := aux_sym_3906 F S ((u : ℤ), 1) hy (h_step_6258 u)
    refine ⟨⟨hff.1, aux_sym_10033.AuxNs2652.mono hff.2.1 (le_trans h_step_39464.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := h_step_7457 S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine aux_sym_8747 S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, aux_sym_3326]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, h_step_31128, h_step_24916, h_step_23036⟩ := aux_sym_10321 F S hy
      (le_trans (by have := pre.fld_374; omega) (Nat.le_self_pow (by norm_num) Q)) h_step_24864
    have h_step_25190 : F.aux_decl_350 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have h_step_50292 := aux_sym_1263 S τ₀ (J ^ (3 / 2 : ℝ)) 1 h_step_31128 one_pos fun s => (h_step_24916 s).trans h_step_25190
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.aux_sym_7269.aux_sym_1946]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      AuxNs2728.aux_le_lem_2853 (aux_sym_3906 F S (0, 1) hy (h_step_6258 0)).2.1
    rw [Nat.cast_mul] at hX
    have h_step_6856 : aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine aux_sym_5135 S _ _ _ _ h_step_50292 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [aux_sym_10020.zero_smul']
    · have aux_sym_6589 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := h_step_23036 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [aux_sym_6589, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [aux_sym_3326]
      exact aux_le_lem_4485 (Nat.one_le_cast.2 hm) aux_sym_6640 h_step_6856 (Nat.cast_nonneg _) (h_step_31128 q) hq h_step_2030

end aux_sym_5167.E.AuxStruct286
