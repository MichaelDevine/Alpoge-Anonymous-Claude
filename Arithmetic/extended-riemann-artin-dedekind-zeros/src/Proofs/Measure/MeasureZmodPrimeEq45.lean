module
public import Proofs.Measure.MeasureZmodPrime137
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem eq_of_nnreal_lem_115 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n (c • a) (c • a) = (c : ℝ) ^ 2 * integralNnrealFinsetDef n a a := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem aux_lt_lem_1029 (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) : aux_sym_7357.aux_decl_302 sc 5 < 1 := by
  unfold aux_sym_7357.aux_decl_302
  have h_step_42554 : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le h_step_42554 aux_sym_9897.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem sqrt_nnreal_le_of_zmod_lem (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (aux_sym_5417 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : AuxNs2909 X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * integralNnrealFinsetDef sc.n (g α) (g α)) -
        aux_sym_7357.aux_decl_302 sc 5 ≤
      aux_sym_2804 ((aux_sym_86.aux_sym_201 (fun _ => Q') v ρ₀ (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have h_step_45126 := aux_sym_86.of_log_nnreal_lem_16 (Q := fun _ => Q) (Q' := fun _ => Q') aux_sym_9897 v aux_sym_6589 ρ₀ hρ J
    (fun α => (J α).aux_sym_3831) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => aux_sym_5417) hnm
  obtain ⟨P, h_step_32314, hP⟩ := AuxNs26.AuxNs6603.exists sc.ω (h_step_45126 X hX) (aux_lt_lem_1029 aux_sym_9897)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P h_step_32314).1
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.fld_2523
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.aux_sym_2272, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have h_step_43576 : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) h_step_43370 _
  have h_step_54612 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have h_step_14156 : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) h_step_43370
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_43576 (by linarith : (0 : ℝ) ≤ sc.T)]
  have aux_sym_1714 : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have h_step_55097 : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, h_step_50981, h_step_25703⟩ := zmod_le_lem_6 (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => aux_sym_1714)
  have h_step_28198 : ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (h_step_25703 α).trans ?_
    rw [div_le_div_iff₀ h_step_54612 (by linarith)]
    exact_mod_cast h_step_14156
  have hd := hP (fun o α => E α o) h_step_50981 h_step_28198
  have hnt := prime_of_zmod_lem (w := w) P h7 sc.n (aux_sym_86.nnrealDef_5 ρ₀ g) (fun φ i => ?_) (fun o α => E α o) h_step_50981 v
  rotate_left
  · exact aux_sym_9833.AuxNs3554.of_nnreal_lem_271 (J (φ, i)).aux_sym_3831 _
  rw [← aux_sym_4249.aux_sym_279.aux_eq_lem_7953 P]
  have h_step_8739 : ∑ φ, primeSumDef (P : ℕ) sc.n (aux_sym_86.nnrealDef_5 ρ₀ g φ) (aux_sym_86.nnrealDef_5 ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * integralNnrealFinsetDef sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold primeSumDef aux_sym_86.nnrealDef_5
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo hs hs, eq_of_nnreal_lem_115]
  rw [h_step_8739] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * integralNnrealFinsetDef sc.n (g α) (g α)) =
      aux_sym_2804 ((w.core P).aux_decl_62 (aux_sym_86.aux_sym_8110 (w := w) P sc.n (aux_sym_86.nnrealDef_5 ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (aux_sym_6881 _)]
  rw [hsq]
  have h_step_35581 := dist_triangle ((w.core P).aux_decl_62 (aux_sym_86.aux_sym_8110 (w := w) P sc.n (aux_sym_86.nnrealDef_5 ρ₀ g) (fun o α => E α o) v))
    (w.A.auxDef_6224 P ((aux_sym_86.aux_sym_201 (fun _ => Q') v ρ₀ (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold aux_sym_2804
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795
