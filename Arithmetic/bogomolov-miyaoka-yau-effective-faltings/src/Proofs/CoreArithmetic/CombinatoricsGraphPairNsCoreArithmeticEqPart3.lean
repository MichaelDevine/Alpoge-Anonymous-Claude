import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open Set Filter Arithmetic2.MilnorWood.Order CoreArithmeticNs52 LinearRecurrenceNs140
open CoreArithmeticNs2042 (CoreArithmeticStruct280)

private theorem core_arithmetic_eq_lem_10626 {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra coeff_ne_zero_of_val_lem
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem core_arithmetic_prop_lem_408 (hw : IsCombinatoricsGraphMemPred) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : Closed2 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : coreArithmeticDef_36 (∅ : Finset (Fin (m + 2))) = 1 := by simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem core_arithmetic_eq_lem_19232 : IsCoreArithmeticEqPred1334 := by
  intro core_arithmetic_eq_lem_7248 core_arithmetic_eq_lem_20266 val_fld_3532 val_fld_3348 val_fld_2442 k d n Q u₀ L a β h_eq_hyp_4572
  obtain ⟨O₁, h_step_hyp_29690, h₁⟩ := val_fld_3532 k d n Q u₀ L a β h_eq_hyp_4572
  obtain ⟨O₂, h_step_hyp_32062, h₂⟩ := val_fld_3348 k d n Q u₀ L a β h_eq_hyp_4572
  obtain ⟨h_step_hyp_44306, h_step_hyp_49722, h₃⟩ := val_fld_2442 k d n Q u₀ L a β h_eq_hyp_4572
  refine ⟨O₁ ∩ O₂ ∩ h_step_hyp_44306, inter_mem (inter_mem h_step_hyp_29690 h_step_hyp_32062) h_step_hyp_49722, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have h_step_hyp_3848 := h₂ u hu₂
  have h_eq_hyp_8094 := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have h_step_hyp_1004 : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine core_arithmetic_eq_lem_20266.val_fld_4972 d (d + n) (Fin k) (Q.j u) (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) (Q.ε' u) (Q.extend u) (core_arithmetic_prop_of_matrix_lem col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [core_arithmetic_prop_of_matrix_lem]
    · intro p' hp' q' hq' hpj h_ne_zero_hyp_424 w hw g hg h_step_hyp_33272
      obtain ⟨i, rfl⟩ := h_step_hyp_1004 p' hpj
      obtain ⟨i', rfl⟩ := h_step_hyp_1004 q' h_ne_zero_hyp_424
      simp only [core_arithmetic_prop_of_matrix_lem, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (h_step_hyp_3848 col (col p) i i' hcol hp' hq' w hw g hg h_step_hyp_33272))
  · intro hgen core_arithmetic_eq_lem_7230
    have hN : u₀.1.PolynomialRingsNs74 := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases coeff_ne_zero_of_val_lem : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
          obtain ⟨π, σ, -, -, h_step_hyp_5392, hπ⟩ :=
            core_arithmetic_eq_lem_20266.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) (Q.ε' u) (Q.extend u)
          obtain ⟨N, val_fld_4070, hN1⟩ := core_arithmetic_eq_lem_7230 (Q.j u i) w
          have hclosed : Closed2 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) {i' | Q.j u i' ∈ core_arithmetic_prop_of_matrix_lem col (Q.j u i)} w := by
            refine ⟨N, val_fld_4070, ?_⟩
            rw [← h_step_hyp_5392, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [core_arithmetic_prop_of_matrix_lem, hi]
        · push Not at coeff_ne_zero_of_val_lem
          convert core_arithmetic_prop_lem_408 core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.sum_eq_lem_1714 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) w using 2
          simp [coeff_ne_zero_of_val_lem _]
      · push Not at hT
        exact (core_arithmetic_eq_lem_7248.val_fld_5382 k d Q.toArtinGaloisNs206 u₀.1 L a β h_eq_hyp_4572.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hε := h_eq_hyp_8094 i i' (hgen hN i) h
    obtain ⟨-, v, -, core_arithmetic_eq_lem_15176⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      core_arithmetic_eq_lem_10626 h_eq_hyp_4572.1.1 h_eq_hyp_4572.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact core_arithmetic_eq_lem_20266.val_fld_5916 (d + n) (Fin k) (Q.ε' u) (core_arithmetic_prop_of_matrix_lem col (Q.m u i)) v (Q.m u i) (by simp [core_arithmetic_prop_of_matrix_lem])
      (Q.m u i') (by simp [core_arithmetic_prop_of_matrix_lem, ht]) (fun e => coeff_ne_zero_of_val_lem (hm e)) core_arithmetic_eq_lem_15176 (hε.symm.trans core_arithmetic_eq_lem_15176) (core_arithmetic_eq_lem_7230 _ v)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
