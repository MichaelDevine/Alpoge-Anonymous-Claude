module

public import Proofs.Topology.EventuallyFilterLog
public import Proofs.Topology.TendstoEventuallyFilter

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs3171
open AuxNs1051

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev distFinsetDef_6 (pos : Λ → AuxNs119) (u : ℕ) :=
  aux_sym_156 (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def distSumDef_4 (pos : Λ → AuxNs119) (hm : aux_sym_340 κ → Λ) (h : ℕ) : Prop :=
  ∀ load : AuxNs2966 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : AuxNs4045 (κ * h) → Λ,
    ∑ s, ∑ i, load s i * dist (pos (π (auxDef_7949 s (auxDef_8380 i false)))) (pos (π (auxDef_7949 s (auxDef_8380 i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (auxDef_172 e))) (pos (hm (aux_decl_670 e))) ≤ 3

theorem of_log_finset_lem_2 [Nontrivial Λ] {pos : Λ → AuxNs119} (hpos : Function.Injective pos) {hm : aux_sym_340 κ → Λ}
    (aux_sym_8282 : distSumDef_4 pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : AuxNs2966 (κ * h) → (aux_sym_7379 → Q) → ℚ) (sz : AuxNs2966 (κ * h) → Fin 4 → ℕ) (aux_sym_2965 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, AuxNs3608 H (R s) (aux_decl_662 auxDef_8380 fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) + 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) +
      u * #(univ : Finset Λ).offDiag ≤ u * m) :
    AuxNs3608 (H ^ (κ * h) ^ 2) (push (hm ∘ aux_decl_670) (aux_decl_423 R)) (aux_sym_9569 m (distFinsetDef_6 pos u)) := by
  obtain ⟨π, aux_sym_7472, aux_sym_9899⟩ := aux_sym_8282 (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (card_lem_55 R sz aux_sym_2965 hR π (hm ∘ aux_decl_670)).aux_lem_4719 ?_
  have aux_sym_8036 : ∀ w : AuxNs2966 (κ * h) × Fin 4 ⊕ aux_sym_340 (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, aux_sym_2965 _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en : AuxNs2966 (κ * h) × Fin 4 ⊕ aux_sym_340 (κ * h) → Bool → Λ :=
    Sum.elim (fun w b => π (auxDef_7949 w.1 (auxDef_8380 w.2 b))) fun e b => cond b ((hm ∘ aux_decl_670) e) (π (auxDef_172 e)) with aux_sym_9403
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine of_log_card_lem_3 en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw : en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [aux_sym_9403, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using aux_sym_7472
    · have hQ : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e : aux_sym_340 (κ * h), 3 * Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (aux_sym_9899 e) hQ
        _ = 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) := by
            have hc : (Fintype.card (aux_sym_340 (κ * h)) : ℝ) = 4 * (κ * h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem aux_le_lem_3181 {g J : ℕ} (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → AuxNs4497 g k} (hτ : τ ∈ aux_sym_4773 g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : AuxNs2966 g → ℝ) (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  have aux_sym_1247 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [aux_sym_4773, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have aux_sym_5417 : Real.log J ≤ 1 / 100 * u * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast h_step_35628) aux_sym_5952
  have h_step_12352 : 100 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) ≤ 2 * (k * g ^ 2) := by
    have e : ∀ s, (k : ℝ) - (τ 0 s 0 : ℕ) = (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) := fun s => by
      have : (((τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℕ) : ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have : 100 * (∑ s, (τ 0 s 1 : ℕ) + ∑ s, (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN : (0 : ℝ) ≤ k * g ^ 2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2 * u * k + 3 * k + 3 / 100 * u * k) * Real.log 2) +
        2 * u * Real.log 2 * ((k : ℝ) - (τ 0 s 0 : ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left aux_sym_5417 (show (0 : ℝ) ≤ 3 * k by positivity)
        linarith
    _ = (2 * u + 3 + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2 * u + 1 / 100 * u + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * (2 / 100 * (k * g ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

end aux_sym_4249.AuxNs389.AuxNs3171
