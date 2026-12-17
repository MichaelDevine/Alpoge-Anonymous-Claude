import Proofs.NumberField.NumberFieldLogEnnreal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5136
variable {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_lem_12051 (e : ℕ) : A.B.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_lem_29929 (h₀ : E.aux_sym_10349 (0, 1)) : A.AuxNs1526 (E.aux_sym_347 (0, 1)) := by
  rw [← E.aux_eq_lem_13012 h₀]
  refine ⟨(E.aux_lem_23067.image (·.aux_sym_347 (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9634, E.aux_eq_lem_8791 _ h₀.1]
  exact AuxStruct26.AuxNs457.map _ (E.aux_lem_23312 (fun v => (E.fin v).2) _ _).1

theorem aux_lem_3719 (h₀ : E.aux_sym_10349 (0, 1)) : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 :=
  E.aux_eq_lem_13012 h₀ ▸ E.aux_lem_3719 h₀.1

theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.aux_sym_9587 v = 0 := by
    ext i j
    have : (E.aux_sym_9587 v i j).natAbs ≤ aux_sym_109 (E.aux_sym_9587 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem aux_le_lem_7763 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * aux_sym_9945 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_step_47210 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_step_47210
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [aux_sym_9945]
  push_cast at this ⊢
  linarith

theorem finset_sum_mem_lem_7 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.aux_sym_377 (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.aux_sym_377 (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end AuxNs5136

open AuxNs5136 in
theorem aux_decl_660 (h_step_49494 : AuxNs3322) (h_step_6888 : AuxNs6256) (h_step_5812 : AuxNs5685) : AuxNs5136 := by
  intro A k E h₀ s
  have hD := h_step_5812 A _ E.aux_sym_5734 (aux_lem_29929 E h₀) (aux_lem_3719 E h₀)
  have lhs : ∑ ℓ ∈ s, finsetSumDef_89 A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.aux_sym_5734),
      ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ := by
    simp only [finsetSumDef_89, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.aux_sym_3481 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · have h_step_23817 : A.D (E.aux_sym_347 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [h_step_23817, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.aux_sym_5734),
        ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.aux_decl_973 e) - A.dg.deg (E.aux_decl_973 (e + 1))) + A.aux_sym_377 ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) +
            4 * aux_sym_9945 (4 * E.aux_sym_5734) := fun e he => by
      have step := h_step_49494 A E h₀ s e
      have aux_sym_2476 : aux_sym_9945 (2 * e + 2) ≤ aux_sym_9945 (4 * E.aux_sym_5734) := aux_lem_27594 (by have := Finset.mem_range.1 he; omega)
      linarith
    have aux_sym_749 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (A.dg.deg (E.aux_decl_973 e) - A.dg.deg (E.aux_decl_973 (e + 1))) =
        A.dg.deg (E.aux_decl_973 0) - A.dg.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_377 ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) =
        -A.D (E.aux_sym_347 (0, 1)) := by
      rw [finset_sum_mem_lem_7, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, aux_sym_749, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have aux_sym_9676 := h_step_6888 A E (2 * E.aux_sym_5734) (by omega) hR
    rw [Finset.sum_neg_distrib] at aux_sym_9676
    have top := A.dg.nonpos _ (aux_lem_12051 E 0)
    have hH := aux_sym_6723 E hR
    have aux_sym_2476 := aux_le_lem_7763 hR hH
    have aux_sym_5417 : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.aux_sym_5734 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := mul_nonneg (by positivity) aux_sym_5417
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
