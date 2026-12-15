import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.CoreArithmetic.CoreArithmeticNs934CoeffEqZero
import Proofs.MatrixLinear.MatrixLinearNs1658CoeffEqZero
import Proofs.MatrixLinear.MatrixLinearNs2366CoeffEqZero
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs648CoeffEqZero

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open MatrixLinearNs1658 CombinatoricsGraphNs648

variable {R : Type} [CommRing R] {g : ℕ}

private theorem polynomial_rings_prop_lem_130 (h_step_hyp_47216 : IsUnit (small g : R)) {k : ℕ} (core_arithmetic_exists_lem_758 : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial core_arithmetic_exists_lem_758 hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ h_step_hyp_47216)

private theorem core_arithmetic_lt_lem_472 {C : CoreArithmeticNs2430 R g} (hg : 0 < g) (hC : C.CoreArithmeticModelNs) : C.top < 2 * g := by
  unfold CoreArithmeticNs2430.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem core_arithmetic_prop_lem_1690 (hS : WittSubspaceNs56) {C D E : CoreArithmeticNs2430 R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.MatrixLinearNs62 D 1 Φ)
    (h2 : D.MatrixLinearNs62 E 1 Ψ) : C.MatrixLinearNs62 E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.val_fld_4804 R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem coeff_eq_zero_lem_66 (k : ℕ) : CoreArithmeticEchelonNs2 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem core_arithmetic_eq_zero_lem_636 (hS : WittSubspaceNs56) (hL : WittSubspaceStruct264) {C : CoreArithmeticNs2430 R g} (hg : 0 < g)
    (h_step_hyp_47216 : IsUnit (small g : R)) (hC : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C' ∧ C'.PolynomialRingsNs34 ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.card_le_of_prime_lem_16 → 2 * g - h.1 < n → C'.coeff_tot_deg_le_of_abs_lem h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := matrix_linear_exists_lem_1262 hS hg h_step_hyp_47216 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', matrix_linear_prop_lem_336 hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have h_step_hyp_43102 := hSt.2.1
    have h_eq_hyp_986 := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have val_fld_5152 : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg h_step_hyp_47216 hC).1 _ _ _ hSt).1
    have h_step_hyp_874 : D.top = C.top := by unfold CoreArithmeticNs2430.top; rw [h_eq_hyp_986]
    have htop := core_arithmetic_lt_lem_472 hg hC
    have matrix_eq_zero_lem_168 : IsUnit ((D.top + n : ℕ) : R) := by
      refine polynomial_rings_prop_lem_130 h_step_hyp_47216 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine polynomial_rings_prop_lem_130 h_step_hyp_47216 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.card_le_of_prime_lem_16 then ↑matrix_eq_zero_lem_168.unit⁻¹ * ((2 * g : ℕ) * D.coeff_tot_deg_le_of_abs_lem h.1) else 0
    have h_step_hyp_58406 : ∀ h : Fin (2 * g), h.1 ∈ D.card_le_of_prime_lem_16 → β h = 0 := fun h hh => by
      simp only [β, h_eq_hyp_986 ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', h_eq_hyp_5892⟩ := matrix_linear_exists_lem_1262 hS hg h_step_hyp_47216 h_step_hyp_43102 hDE β h_step_hyp_58406
    obtain ⟨Ψ, hΨ, -⟩ := h_eq_hyp_5892.2.2.2
    have h_step_hyp_18442 : C.MatrixLinearNs62 D' 1 (Φ.trans Ψ) := core_arithmetic_prop_lem_1690 hS hΦ hΨ
    have h_le_hyp_15136 : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg h_step_hyp_47216 h_step_hyp_43102).1 _ _ _ h_eq_hyp_5892).1
    have h_step_hyp_44580 : D'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16 := h_eq_hyp_5892.2.2.1.trans h_eq_hyp_986
    obtain ⟨b', hb', -⟩ := (hL R g C hg h_step_hyp_47216 hC).2 D' (Φ.trans Ψ) h_eq_hyp_5892.2.1 h_step_hyp_18442 h_le_hyp_15136
    refine ⟨b', D', h_step_hyp_44580 ▸ hb', matrix_linear_prop_lem_336 hS hC hE h_eq_hyp_5892.2.1 h_step_hyp_44580 h_step_hyp_18442, fun h hh hlt => ?_⟩
    have h_diff_hyp_40 : h.1 ∉ D.card_le_of_prime_lem_16 := h_eq_hyp_986 ▸ hh
    have key := combinatorics_graph_lt_lem_660 hS hg h_step_hyp_47216 h_step_hyp_43102 hDE val_fld_5152 n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) h_eq_hyp_5892 h h_diff_hyp_40
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have linear_recurrence_eq_lem_500 := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at linear_recurrence_eq_lem_500
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at linear_recurrence_eq_lem_500
      exact (h2g.mul_right_eq_zero).mp linear_recurrence_eq_lem_500

theorem combinatorics_graph_eq_lem_882 : IsWittSubspaceEqPred1564 := by
  intro hS hL R _ g C hg h_step_hyp_47216 hC hE
  refine ⟨MatrixLinearNs2366.matrix_linear_prop_lem_1386 hg h_step_hyp_47216 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, h_exp_le_hyp_114, hz⟩ := core_arithmetic_eq_zero_lem_636 hS hL hg h_step_hyp_47216 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg h_step_hyp_47216 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      MatrixLinearNs2366.matrix_linear_prop_lem_1386 hg h_step_hyp_47216 hSt.2.1 h_exp_le_hyp_114⟩, h_exp_le_hyp_114⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' h_step_hyp_30238 h_step_hyp_42678
    obtain ⟨b, hSt, h_step_hyp_11622⟩ := (hL R g C hg h_step_hyp_47216 hC).2 C' Φ hC' h_step_hyp_42678 hN'.1
    rw [h_step_hyp_30238] at hSt
    have h_ne_hyp_124 : C'.top = C.top := by unfold CoreArithmeticNs2430.top; rw [h_step_hyp_30238]
    have htop := core_arithmetic_lt_lem_472 hg hC
    have polynomial_rings_eq_lem_496 : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases val_fld_2332 : h.1 ∈ C.card_le_of_prime_lem_16
        · exact hSt.1 h val_fld_2332
        have hn : 1 ≤ n := by omega
        have linear_recurrence_eq_lem_500 := (combinatorics_graph_lt_lem_660 hS hg h_step_hyp_47216 hC hE hN.1 n hn b ih hSt h val_fld_2332).2 heq
        have e1 : C.coeff_tot_deg_le_of_abs_lem h.1 = 0 := hN.2 h.1 h.2 val_fld_2332
        have e2 : C'.coeff_tot_deg_le_of_abs_lem h.1 = 0 := hN'.2 h.1 h.2 (h_step_hyp_30238 ▸ val_fld_2332)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at linear_recurrence_eq_lem_500
        have matrix_eq_zero_lem_168 : IsUnit ((C.top + n : ℕ) : R) := by
          refine polynomial_rings_prop_lem_130 h_step_hyp_47216 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (matrix_eq_zero_lem_168.mul_right_eq_zero).mp linear_recurrence_eq_lem_500
    have hb : b = 0 := funext fun h => polynomial_rings_eq_lem_496 (2 * g + 1) h (by omega)
    have matrix_eq_lem_224 : C.polynomial_rings_eq_lem_74 b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine polynomial_rings_prop_lem_130 h_step_hyp_47216 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (coeff_eq_zero_lem_66 _)).unique
      ⟨h_step_hyp_42678.1, matrix_eq_lem_224 ▸ h_step_hyp_11622⟩ ⟨(hS.val_fld_4804 R).1, rfl⟩
    have h_eq_hyp_6194 : C'.ring = C.ring := by
      rw [← h_step_hyp_42678.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.val_fld_5560 R g C hC).2.2.1 C' hC' h_step_hyp_30238 h_eq_hyp_6194, hΦ⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
