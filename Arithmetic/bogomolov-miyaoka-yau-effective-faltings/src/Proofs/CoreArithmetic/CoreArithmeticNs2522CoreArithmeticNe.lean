import Proofs.WittSubspace.WittSubspaceNs1178SuppSumMemPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522AbelianHeightsLog
import Proofs.AbelianHeights.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.MatrixLinear.MatrixLinearNs122LogHeightSum

open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open WittSubspaceNs424 CombinatoricsGraphNs334

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

private theorem core_arithmetic_ne_zero_lem_538 (g : ℕ) : coreArithmeticDef_1530 g ≠ 0 := by
  unfold coreArithmeticDef_1530
  positivity

theorem core_arithmetic_ne_zero_lem_132 (g : ℕ) : 8 ∣ coreArithmeticDef_1530 g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem core_arithmetic_ne_zero_lem_548 (e : ℕ → ℕ) (g : ℕ) : coreArithmeticDef_1824 e g ≠ 0 :=
  mul_ne_zero (core_arithmetic_ne_zero_lem_538 g) (Nat.factorial_ne_zero _)

theorem core_arithmetic_prop_lem_2826 (h : PolynomialRingsNs780 e C) {g M : ℕ} (hM : M ≠ 0) (hd : coreArithmeticDef_1824 e g ∣ M) :
    CoreArithmeticNs1016 g M (sumDef_642 e C g M) :=
  sum_mem_lem_756 h witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28
    (witt_subspace_prop_lem_376 witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (core_arithmetic_ne_zero_lem_132 g)))
    ((matrix_abs_prop_lem g).core_arithmetic_prop_lem_2978 core_arithmetic_eq_lem_21238 abs_eq_lem_796 (core_arithmetic_ne_zero_lem_538 g)) hM hd
    ((matrix_abs_prop_lem g).combinatorics_graph_prop_lem_1610 core_arithmetic_eq_lem_21238 abs_eq_lem_796 core_arithmetic_eq_lem_9618 core_arithmetic_le_lem_2936 combinatorics_graph_eq_lem_328 (by
      positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (core_arithmetic_ne_zero_lem_132 g)) ((dvd_mul_right _ _).trans hd))

theorem computable_eq_lem_168 (h : PolynomialRingsNs780 e C) : IsWittSubspaceNeZeroPred26 (coreArithmeticDef_1824 e) (coreArithmeticDef_2866 e C) :=
  fun g =>
  ⟨core_arithmetic_ne_zero_lem_548 e g, (core_arithmetic_ne_zero_lem_132 g).mul_right _,
    core_arithmetic_prop_lem_2826 h (core_arithmetic_ne_zero_lem_548 e g) dvd_rfl⟩

private theorem computable_eq_lem_704 :
    Computable coreArithmeticDef_1530 ∧ Computable fun g => computableDef_38 g (coreArithmeticDef_1530 g) :=
  have h : Computable coreArithmeticDef_1530 := by
    unfold coreArithmeticDef_1530
    fun_prop
  ⟨h, computable_eq_lem_1060.comp .id h⟩

theorem computable_eq_lem_600 (he : Computable e) : Computable (coreArithmeticDef_1710 e) := by
  have h := (WittSubspaceNs1178.computable_eq_lem_1238 he).comp
    ((computable_eq_lem_682 computable_eq_lem_1060).2.comp
      (Computable.id.pair computable_eq_lem_704.1))
  unfold coreArithmeticDef_1710
  simpa only [id] using h

theorem computable_eq_lem_532 (he : Computable e) : Computable (coreArithmeticDef_1824 e) := by
  have ⟨h₁, h₂⟩ := computable_eq_lem_704
  have h₃ := (computable_eq_lem_682 computable_eq_lem_1060).1.comp (Computable.id.pair h₁)
  have h := LinearRecurrenceNatNs4.computable_eq_lem_1212 h₁ (LinearRecurrenceNatNs4.computable_eq_lem_1208
    (LinearRecurrenceNatNs4.computable_eq_lem_1048 (LinearRecurrenceNatNs4.computable_eq_lem_1048 (computable_eq_lem_600 he)
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_1212 h₃
      (LinearRecurrenceNatNs4.computable_eq_lem_512 h₁ (LinearRecurrenceNatNs4.computable_eq_lem_1212 (.const 2) .id))) h₂))
      h₂))
  unfold coreArithmeticDef_1824 degree_2
  simpa only [id, coreArithmeticDef_1710] using h

theorem computable_eq_lem_626 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (coreArithmeticDef_2866 e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => coreArithmeticDef_1710 e x.1 := (computable_eq_lem_600 he).comp .fst
  have h₂ : Computable fun g =>
    abelianHeightsDef_44 (coreArithmeticDef_714 g (coreArithmeticDef_1824 e g) (4 * (g + 1).factorial)) :=
    computable_eq_lem_1332.comp (computable_eq_lem_744 .id (computable_eq_lem_532 he) (by fun_prop))
  exact LinearRecurrenceNatNs4.computable_eq_lem_1048 (LinearRecurrenceNatNs4.computable_eq_lem_1212
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 h₁ (LinearRecurrenceNatNs4.computable_eq_lem_1048 (h₂.comp .fst)
    (.const 1))) .snd)
    (LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338
      (LinearRecurrenceNatNs4.computable_eq_lem_790 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end CoreArithmeticNs2522
