import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_1304 : IsMatrixLinearEqPred1096 := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_norm_le_hyp_172, h_step_hyp_22738, -, -⟩ := hS L S
  obtain ⟨-, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨core_arithmetic_eq_lem_15176, hfe⟩ := (h_step_hyp_22738 D.val_fld_652 β hn).2 hβ
  obtain ⟨matrix_eq_lem_224, coeff_ne_zero_of_val_lem, hff, hγ⟩ := h_norm_le_hyp_172 β hn core_arithmetic_eq_lem_15176
  have hw := (hγ _ (S.artin_galois_ne_zero_lem_92.2 matrix_eq_lem_224)).2 (.inr rfl)
  have hd : S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := (D.val_fld_652.2 _ (S.artin_galois_ne_zero_lem_92.2 hn)).2 (by
    rw [S.prop_fld_1118]; exact (mem_filter.1 hβ).2)
  have hPQ : S.matrix_linear_eq_lem_3368 β ≠ S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) := fun h => coeff_ne_zero_of_val_lem (S.inj_bij_eq_lem_2 h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ matrix_eq_lem_224
  have matrix_linear_le_lem_2040 := fun k => linear_recurrence_eq_lem_486 k β
  have polynomial_rings_le_lem_1078 := fun k => linear_recurrence_eq_lem_486 k (S.log_eventually_lem_8 β)
  have core_arithmetic_le_lem_1400 := fun k => (linear_recurrence_eq_lem_486 k (S.matrix_linear_eq_lem_3368 β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.coreArithmeticDef_324, (G.π ^ k) β ∈ S.coreArithmeticDef_324 ∧ S.log_eventually_lem_8 ((G.π ^ k) β) = (G.π ^ k) (S.log_eventually_lem_8 β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(linear_recurrence_eq_lem_500 _).2.2 (ih β h).1, linear_recurrence_eq_lem_320 _ (ih β h).1⟩
  rcases hP : S.matrix_linear_eq_lem_3368 β with ⟨w, P⟩
  rcases hQ : S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.val_fld_652.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : Place L (S.K w')}, (⟨w', A⟩ : S.CoreArithmeticNs3758) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.log_eventually_lem_8 β) = S.log_eventually_lem_8 β := by rw [← (kf k β hβ).2, h]
    have p1 := (matrix_linear_le_lem_2040 k).2
    have p2 := (polynomial_rings_le_lem_1078 k).2
    have core_arithmetic_ne_zero_lem_70 := core_arithmetic_le_lem_1400 k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at core_arithmetic_ne_zero_lem_70
    obtain ⟨ψ, hψ⟩ := linear_recurrence_eq_lem_844 k w' core_arithmetic_ne_zero_lem_70.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have mvpoly_poly_eq_lem_1986 := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(IsAbsExistsPred256 φ β.2 * IsAbsExistsPred256 φ' (S.log_eventually_lem_8 β).2)) * mvpoly_poly_eq_lem_1986
  · have h' : G.π (S.log_eventually_lem_8 β) = β := by rw [← linear_recurrence_eq_lem_320 β hβ, h, hff]
    have p1 := (matrix_linear_le_lem_2040 1).2
    have p2 := (polynomial_rings_le_lem_1078 1).2
    have core_arithmetic_ne_zero_lem_70 := core_arithmetic_le_lem_1400 1
    rw [show (G.π ^ 1) β = S.log_eventually_lem_8 β from h] at p1
    rw [show (G.π ^ 1) (S.log_eventually_lem_8 β) = β from h'] at p2
    rw [p1, hP, hQ] at core_arithmetic_ne_zero_lem_70
    obtain ⟨ψ, hψ⟩ := linear_recurrence_eq_lem_844 1 w' core_arithmetic_ne_zero_lem_70.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (linear_recurrence_eq_lem_372 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
