import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5
import Proofs.ArtinGalois.ArtinGaloisNs2590CoreArithmeticExists

open Function

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs372
open Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem core_arithmetic_eq_of_abs_lem_10 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (sum_eq_lem_1714 ε v l).2.Sublist l
  | _, [] => by simp [sum_eq_lem_1714]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [sum_eq_lem_1714, h, ↓reduceIte]
      exact (core_arithmetic_eq_of_abs_lem_10 ε _ l).cons_cons i
    · simp only [sum_eq_lem_1714, h, ↓reduceIte]
      exact (core_arithmetic_eq_of_abs_lem_10 ε v l).cons i

private theorem core_arithmetic_eq_lem_22442 (hN : DyadicSignedPlaquetteExpansion) (k : List (Fin d)) (hk : PolynomialRingsNs6 k) : sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (abs_sum_exists_of_deg_lem k)
  have hs : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem k)) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem k)) = abs_sum_exists_of_deg_lem k :=
    Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = abs_sum_exists_of_deg_lem k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem core_arithmetic_lt_of_abs_lem_10 : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → coreArithmeticDef_2112 k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [coreArithmeticDef_2112]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := core_arithmetic_lt_of_abs_lem_10 (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [coreArithmeticDef_2112, ih]
    simp only [matrix_linear_eq_lem_192, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), derivDef_8 ε w (coreArithmeticDef_36 S) = abs_sum_exists_of_deg_lem k ∧
      sum_exists_of_lin_indep_lem (derivDef_8 ε w (coreArithmeticDef_36 S)) = k ∧ (k ≠ [] → coreArithmeticDef_330 (derivDef_8 ε w (coreArithmeticDef_36 S)) = k.length - 1) := by
  set h_eq_hyp_7516 := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : coreArithmeticDef_36 S = abs_sum_exists_of_deg_lem h_eq_hyp_7516 := rfl
  refine ⟨(sum_eq_lem_1714 ε w h_eq_hyp_7516).2, ?_⟩
  have h_step_hyp_28732 : derivDef_8 ε w (coreArithmeticDef_36 S) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε w h_eq_hyp_7516).2 := by rw [hc]; exact ((hW d V ε w).1 h_eq_hyp_7516).2
  have h_eq_hyp_6708 : ((sum_eq_lem_1714 ε w h_eq_hyp_7516).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (core_arithmetic_eq_of_abs_lem_10 ε w h_eq_hyp_7516)
  have h_step_hyp_26672 : PolynomialRingsNs6 (sum_eq_lem_1714 ε w h_eq_hyp_7516).2 := h_eq_hyp_6708.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨h_step_hyp_28732, by rw [h_step_hyp_28732, core_arithmetic_eq_lem_22442 hN _ h_step_hyp_26672], fun coeff_ne_zero_of_val_lem => ?_⟩
  rw [h_step_hyp_28732, (hB (d + 2)).1 _ h_step_hyp_26672, core_arithmetic_lt_of_abs_lem_10 _ h_eq_hyp_6708 coeff_ne_zero_of_val_lem]

theorem sum_mem_lem_918 (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (hC : IsCardAbsSumExistsPred)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (core_arithmetic_eq_lem_15176 : Closed2 ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)) v),
        ((sum_exists_of_lin_indep_lem (derivDef_8 ε ((fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S))^[j] v) (coreArithmeticDef_36 S))).length : ℤ) =
      2 * (minimalPeriod (fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)) v : ℤ) - 2 := by
  classical
  set c := coreArithmeticDef_36 S with hc
  set f : V → V := fun w => combinatoricsGraphDef_16 ε w c with hf
  have W := hW d V ε
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j v, combinatoricsGraphDef_16 ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((sum_exists_of_lin_indep_lem (derivDef_8 ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec core_arithmetic_eq_lem_15176
  set m := Nat.find core_arithmetic_eq_lem_15176 with h_step_hyp_22828
  have artin_galois_exists_of_submodule_matrix_lem : ∀ j, 0 < j → j < m → derivDef_8 ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min core_arithmetic_eq_lem_15176 hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : derivDef_8 ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, submodule_le_lem_172, -⟩ := pass hN hB hW ε S v
      have core_arithmetic_exists_lem_758 : k = [] := by
        rw [← submodule_le_lem_172, h1, show (1 : Order.CoreArithmeticNs212 (d + 2)) = abs_sum_exists_of_deg_lem [] from rfl, core_arithmetic_eq_lem_22442 hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S))).length : ℤ) = 2 * 1 - 2
      rw [submodule_le_lem_172, core_arithmetic_exists_lem_758]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => artin_galois_exists_of_submodule_matrix_lem j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : derivDef_8 ε v (c ^ (n + 1)) * derivDef_8 ε u c = 1 := by
        rw [hu, ← deriv_coeff_nat_deg_le_lem_6, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : derivDef_8 ε v (c ^ (n + 1)) = (derivDef_8 ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, submodule_le_lem_172, hw⟩ := pass hN hB hW ε S u
      have h_ne_hyp_406 : k ≠ [] := by
        rintro rfl
        apply artin_galois_exists_of_submodule_matrix_lem (n + 1) (by omega) (by omega)
        rw [hinv]
        show (derivDef_8 ε u (coreArithmeticDef_36 S))⁻¹ = 1
        rw [hk]
        simp [abs_sum_exists_of_deg_lem]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw h_ne_hyp_406] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ j)) (coreArithmeticDef_36 S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, deriv_coeff_nat_deg_le_lem_6]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((sum_exists_of_lin_indep_lem (derivDef_8 ε u (coreArithmeticDef_36 S))).length : ℤ) = k.length
        rw [submodule_le_lem_172]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← deriv_coeff_nat_deg_le_lem_6, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with h_step_hyp_13888
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have polynomial_rings_eq_lem_1442 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have matrix_linear_iff_lem_194 : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with polynomial_rings_eq_lem_774 | norm_le_lem_540
  · have : q = 1 := by omega
    subst this
    rw [matrix_linear_iff_lem_194] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have h_le_hyp_12590 : (2 : ℤ) ≤ q := by exact_mod_cast norm_le_lem_540
    have h_eq_hyp_1326 : (q : ℤ) * (2 * p - L) = 2 := by rw [matrix_linear_iff_lem_194] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have h_step_hyp_14030 : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst h_step_hyp_14030
    set g := derivDef_8 ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := artin_galois_exists_of_submodule_matrix_lem p hp (by omega)
    have h_step_hyp_33272 : combinatoricsGraphDef_16 ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, deriv_coeff_nat_deg_le_lem_6]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, deriv_coeff_nat_deg_le_lem_6, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact ArtinGaloisNs2590.artin_galois_ne_lem_106 hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) h_step_hyp_33272 hg1 hgg

end Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs372
