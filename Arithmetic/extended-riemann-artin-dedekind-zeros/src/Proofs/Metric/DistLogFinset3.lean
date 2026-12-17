module

public import Proofs.Topology.EventuallyFilterLog3
public import Proofs.Topology.EventuallyFilterExp5

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs3171
open AuxNs1051

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev distFinsetDef_6 (pos : Λ → AuxNs119) (u : ℕ) :=
  aux_sym_156 (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def distSumDef_4 (pos : Λ → AuxNs119) (hm : aux_sym_340 κ → Λ) (h : ℕ) : Prop :=
  ∀ load : AuxNs2966 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : AuxNs4045 (κ * h) → Λ,
    ∑ s, ∑ i, load s i *
        dist (pos (π (auxDef_7949 s (auxDef_8380 i false)))) (pos (π (auxDef_7949 s (auxDef_8380 i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (auxDef_172 e))) (pos (hm (aux_decl_670 e))) ≤ 3

theorem of_log_finset_lem_2 [Nontrivial Λ] {pos : Λ → AuxNs119} (hpos : Function.Injective pos)
    {hm : aux_sym_340 κ → Λ} (aux_sym_8282 : distSumDef_4 pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : AuxNs2966 (κ * h) → (aux_sym_7379 → Q) → ℚ) (sz : AuxNs2966 (κ * h) → Fin 4 → ℕ) (aux_sym_2965 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, AuxNs3608 H (R s) (aux_decl_662 auxDef_8380 fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) +
      4 * (κ * h) * (3 * Real.log (Fintype.card Q)) + u * #(univ : Finset Λ).offDiag ≤ u * m) :
    AuxNs3608 (H ^ (κ * h) ^ 2) (push (hm ∘ aux_decl_670) (aux_decl_423 R)) (aux_sym_9569 m (distFinsetDef_6 pos u)) := by
  obtain ⟨π, hπ, h_step_33904⟩ := aux_sym_8282 (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  have : ∀ w : AuxNs2966 (κ * h) × Fin 4 ⊕ aux_sym_340 (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | e)
    exacts [⟨⟨0, aux_sym_2965 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  have hab (a b : Λ) : a = b ∨ (a, b) ∈ (univ : Finset Λ).offDiag ∧
      dist (pos (a, b).1) (pos (a, b).2) ≤ dist (pos a) (pos b) :=
    (eq_or_ne a b).imp_right fun h => ⟨by simpa using h, le_rfl⟩
  refine (card_lem_55 R sz aux_sym_2965 hR π (hm ∘ aux_decl_670)).aux_lem_4719 (of_log_card_lem_3 _ _
    (Sum.elim (fun w => dist (pos (π (auxDef_7949 w.1 (auxDef_8380 w.2 false))))
      (pos (π (auxDef_7949 w.1 (auxDef_8380 w.2 true)))))
      fun e => dist (pos (π (auxDef_172 e))) (pos (hm (aux_decl_670 e))))
    ?_ (by exact_mod_cast hu) ?_ (by rintro (w | e) <;> exact dist_nonneg)
    (by rintro (w | e) <;> exact hab _ _) ?_)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
    exact ⟨(a, b), by simpa using hab⟩
  · rintro ⟨a, b⟩ he
    exact dist_pos.2 (hpos.ne (by simpa using he))
  · refine le_trans (add_le_add ?_ le_rfl) hlen
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine add_le_add ((sum_le_sum fun s _ => sum_le_sum fun i _ => ?_).trans hπ) ?_
    · show dist (pos (π (auxDef_7949 s (auxDef_8380 i false)))) (pos (π (auxDef_7949 s (auxDef_8380 i true)))) *
        Real.log (Fintype.card (Fin (sz s i))) ≤ Real.log (sz s i) * _
      rw [Fintype.card_fin, mul_comm]
    · refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h_step_33904 e)
        (Real.log_natCast_nonneg _)).trans_eq ?_
      show ∑ _ : aux_sym_340 (κ * h), 3 * Real.log (Fintype.card (Fin (Fintype.card Q))) = _
      simp only [Fintype.card_fin, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast; ring

theorem aux_le_lem_3181 {g J : ℕ} (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → AuxNs4497 g k} (hτ : τ ∈ aux_sym_4773 g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : AuxNs2966 g → ℝ)
    (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  simp only [aux_sym_4773, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at hτ
  obtain ⟨hs, h2, h1⟩ := hτ
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ' : Real.log J ≤ u / 100 * Real.log 2 := by
    refine (Real.log_le_log (by exact_mod_cast h_step_35628) aux_sym_5952).trans_eq ?_
    rw [Real.log_rpow two_pos]; ring
  have hD : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ) ≤ 2 * (k * g ^ 2) := by
    have : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by
      rw [sum_add_distrib]; generalize k * g ^ 2 = a at *; omega
    exact_mod_cast this
  calc ∑ s, x s ≤ ∑ s, ((2 * u * k + 3 * k) * Real.log 2 + 3 * k * Real.log J +
        2 * u * Real.log 2 * ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ)) := by
        refine sum_le_sum fun s _ => (hx s).trans_eq ?_
        have := hs 0 s
        simp only [Fin.sum_univ_three] at this
        rw [show (k : ℝ) = (τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) by
          exact_mod_cast this.symm]
        ring
    _ ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (3 * k)),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ u * Real.log 2),
        mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ k * g ^ 2 * Real.log 2)]

end aux_sym_4249.AuxNs389.AuxNs3171
