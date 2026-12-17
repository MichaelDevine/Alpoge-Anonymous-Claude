module
public import Proofs.Finset.LogFinsetSumLe2
public import Proofs.Finset.LogFinsetCardIff3
public import Proofs.Finset.FinsetSumLe12
public import Proofs.Finset.FinsetLe2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs11
open Finset Real LogFinsetNs3
open scoped Classical

private lemma aux_le_lem_1654 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma aux_le_lem_10016 {Ω : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem sum_le_lem_204 (aux_sym_8186 : logDef_2) (ε : ℝ) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : aux_sym_4778 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.sumDef_69 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.aux_sym_10912 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.aux_sym_10912 (fun ω => A (c ω) (Z ω)) * μ.aux_sym_10912 (fun ω => B (V ω))) →
    μ.auxDef_4843 W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.aux_sym_10912 (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.aux_sym_10912 (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.auxDef_13926 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) *
        logDef_113 (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) +
        μ.aux_sym_10912 (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, h_step_2038, hW⟩ := ExpLogNs8.aux_lem_14364 ε hε aux_sym_3785
  refine ⟨θ, hθ, h_step_2038, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind aux_sym_6395 r R hR hrR hneg h_step_47934 η hη
  have hw' := hμ.1
  have h_step_33797 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have h_step_8070 : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := LogFinsetNs6.aux_iff_lem_1723 (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.aux_sym_10912 (fun ω => (R : ℤ) < V ω) with h_step_1823
  have hw0 : 0 ≤ w := aux_le_lem_10016 μ hμ _
  have h_step_9057 : w ≤ θ := (LogFinsetNs6.aux_le_lem_8130 μ hw' fun ω _ h => by omega).trans h_step_47934
  have hM : ∀ l, 0 ≤ μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l) ∧
      μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (aux_le_lem_10016 μ hμ _) (aux_le_lem_10016 μ hμ _), div_le_one_of_le₀ ?_ (aux_le_lem_10016 μ hμ _)⟩
    exact aux_le_lem_1654 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (logDef_113 (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 h_step_9057 hη
  choose t q aux_sym_9449 aux_sym_799 aux_sym_2439 aux_sym_1386 hbound using hex
  have step : ∀ j ∈ range R, μ.auxDef_13926 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => LogFinsetNs7.log_sum_le_lem_67 aux_sym_8186 μ Z V c W hμ aux_sym_6395 _ t q aux_sym_9449 aux_sym_799 aux_sym_2439 aux_sym_1386
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have h_step_27702 : ∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) = 1 := by
    have := ConvexLogNs.sum_eq_lem_695 μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold aux_sym_4778.aux_sym_10912
    simpa using hμ.2
  have aux_sym_5201 : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.aux_sym_10912 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.aux_sym_10912 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.aux_sym_10912 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_113
        (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.aux_sym_10912 (fun ω => c ω = l) with hm
    set A := μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with h_step_49589
    set P := A / m with h_step_27095
    have hm0 : 0 ≤ m := aux_le_lem_10016 μ hμ _
    have h_step_37854 : 0 ≤ A := aux_le_lem_10016 μ hμ _
    have h_step_5902 : A ≤ m := aux_le_lem_1654 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_step_5902) h_step_37854
      · rw [h_step_27095]; field_simp
    have aux_sym_5336 : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (aux_sym_9449 l).le (aux_sym_799 l).le]
    have aux_sym_5555 : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [aux_sym_799 l] : 0 ≤ 1 - t l) (by linarith [aux_sym_9449 l])]
    have aux_sym_3657 : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (aux_sym_2439 l).le (aux_sym_1386 l).le]
    have aux_sym_9236 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [aux_sym_1386 l] : 0 ≤ 1 - q l) (by linarith [aux_sym_2439 l])]
    have Sc : ∑ j ∈ range R, (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => aux_le_lem_1654 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (h_step_8070 _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have aux_sym_2947 : (μ.aux_sym_10912 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg h_step_37854
    have aux_sym_4384 : (μ.aux_sym_10912 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left h_step_47934 h_step_37854
    have aux_sym_6491 : (μ.aux_sym_10912 fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have h_step_54651 := FinsetSumNs6.sum_le_lem_69 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (AuxNs863.aux_lem_82 R r (2 * R) (Z ω)))
    have h_step_13681 := FinsetSumNs6.sum_le_lem_69 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (AuxNs863.aux_lem_82 R r (2 * R) (Z ω + r)))
    have aux_sym_8460 : ∑ j ∈ range R, (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.aux_sym_10912 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => LogFinsetNs6.aux_le_lem_3045 μ hw' fun ω _ h => by
          have h1 := (h_step_8070 _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((h_step_8070 _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_step_37854
      have aux_sym_10106 := mul_le_mul_of_nonneg_left aux_sym_2947 (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have aux_sym_5898 : ∑ j ∈ range R, (μ.aux_sym_10912 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.aux_sym_10912 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.aux_sym_10912 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.aux_sym_10912 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (LogFinsetNs6.aux_le_lem_3045 μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (LogFinsetNs6.aux_le_lem_3045 μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((h_step_8070 _ _).mpr h')
        have h2 := (h_step_8070 _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, aux_sym_6491]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_step_37854
      have aux_sym_10106 := mul_le_mul_of_nonneg_left aux_sym_4384 (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← h_step_49589, ← hm, ← h_step_27095] at hb
    have f1 := mul_le_mul_of_nonneg_right aux_sym_8460 aux_sym_5336
    have aux_sym_2616 := mul_le_mul_of_nonneg_right Sc aux_sym_3657
    have aux_sym_9157 := mul_le_mul_of_nonneg_right aux_sym_5898 aux_sym_9236
    rw [hA] at f1 aux_sym_2616 aux_sym_9157
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (logDef_113 P + w) + η)) =
        R * m * (3 * ε / 256 * (logDef_113 P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.aux_sym_10912 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_113
        (μ.aux_sym_10912 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum aux_sym_5201
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_step_27702, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end AuxNs3019.AuxNs6261.LogFinsetNs11
