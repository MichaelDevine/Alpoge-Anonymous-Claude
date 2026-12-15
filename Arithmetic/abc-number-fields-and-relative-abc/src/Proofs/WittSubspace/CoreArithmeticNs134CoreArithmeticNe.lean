import Proofs.WittSubspace.WittSubspaceNs334SumPrime2
import Proofs.CoreArithmetic.CoreArithmeticNs2226TensorLiouvilleLtPart2
import Proofs.WittSubspace.WittSubspaceNs334Matrix622Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEqPart7
import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLePart2
import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEq
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs340
variable {A : ConvexMeasureReductionNs} {k : ℕ}

theorem core_arithmetic_ne_of_prime_lem (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 e) (E.polynomialRingsDef_1168 e) ≠ ⊤ := by
  have sum := A.dg.summable (WittSubspaceNs806.ev 0 e) (E.polynomialRingsDef_1168 e) (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_le_of_prime_lem_16 (primeDef_116 : WittSubspaceNs334.CoreArithmeticNs2316) (E : A.B.WittSubspaceNs624 k) {s u : A.CoreArithmeticNs16} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.MatrixLinearNs2764 (0, 1)) (h1 : E.MatrixLinearNs2764 ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.IsCoreArithmeticNePred24 ℓ (u ^ G) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
        ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      WittSubspaceNs334.sumPrimeDef_2 A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.IsCoreArithmeticNePred24 ℓ (u ^ G) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
    ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 h0 ▸ E.convex_measure_eq_lem_882 h0.1
  have hI1 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((s : A.F), 1)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 h1 ▸ E.convex_measure_eq_lem_882 h1.1
  have h_le_hyp_10348 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.PolynomialRingsNs1248)).image (fun j : ℕ => (E.PolynomialRingsNs1248 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.PolynomialRingsNs1248 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.PolynomialRingsNs1248 : ℝ) := by exact_mod_cast h
      have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.convex_measure_eq_lem_120 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.convex_measure_eq_lem_120 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.PolynomialRingsNs1248 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, CoreArithmeticNs2482.IsCoreArithmeticNePred24, e0, e1]
      rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.PolynomialRingsNs1248 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.PolynomialRingsNs1248 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.PolynomialRingsNs1248 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.convex_measure_eq_lem_120 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, CoreArithmeticNs2482.IsCoreArithmeticNePred24, e0]
      rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 (((A.B.IsPolynomialRingsExistsPred102 ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have core_arithmetic_prop_lem_2620 : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      f ((E.PolynomialRingsNs1248 : ℤ) - j) ≤ (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))).toReal := by
    intro j _
    have core_arithmetic_exists_lem_630 := primeDef_116 A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, CoreArithmeticNs2482.IsCoreArithmeticNePred24]
    push_cast
    exact ENNReal.toReal_mono (core_arithmetic_ne_of_prime_lem E ℓ (j + 1)) core_arithmetic_exists_lem_630
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), f ((E.PolynomialRingsNs1248 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1))
        (E.polynomialRingsDef_1168 (j + 1))).toReal :=
        Finset.sum_le_sum core_arithmetic_prop_lem_2620
    _ = WittSubspaceNs334.sumPrimeDef_2 A E ℓ := rfl

theorem log_abs_le_lem_158 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        logDef_84 2000 k R H := by
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logDef_84
  push_cast at diff_on_diff_exists_lem_8 hsq ⊢
  nlinarith [mul_nonneg hsq diff_on_diff_exists_lem_8]

end CoreArithmeticNs340

open CoreArithmeticNs340 in
theorem core_arithmetic_eq_lem_586 (h_step_hyp_6654 : WittSubspaceNs334.CombinatoricsGraphNs806) (primeDef_116 : WittSubspaceNs334.CoreArithmeticNs2316) : IsPrimeSumExistsPred := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.MatrixLinearNs2764 (0, 1) := by
    have h := CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.MatrixLinearNs2764 ((s : A.F), 1) := CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C hsN
  have h_step_hyp_13264 : C.convex_measure_eq_lem_120 0 = C.E.convex_measure_eq_lem_120 (0, 1) := by simp [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120]
  have h_eq_hyp_1778 : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  set WittSubspaceNs134 : ℝ := ∑ v, A.D (z v) - A.D (C.convex_measure_eq_lem_120 0) + logDef_84 2000 k R H with h_step_hyp_47116
  set f : ℤ → ℝ := fun a => A.B.logPrimeSumDef_12 q (u ^ G) ((C.convex_measure_eq_lem_120 0).step a)
      ((C.convex_measure_eq_lem_120 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ WittSubspaceNs134 := by
    classical
    set S := (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_step_hyp_6654 A C.E h0 S
    rw [h_eq_hyp_1778, C.convex_measure_eq_lem_4866] at hT
    simp only [C.convexMeasureDef_462] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.IsCoreArithmeticNePred24 ℓ (u ^ G) ((C.E.convex_measure_eq_lem_120 (0, 1)).step a)
            ((C.E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, CoreArithmeticNs2482.logPrimeSumDef_12, Finset.mul_sum, ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * WittSubspaceNs334.sumPrimeDef_2 A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_le_of_prime_lem_16 primeDef_116 C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, WittSubspaceNs334.sumPrimeDef_2 A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ WittSubspaceNs134 := by
          rw [h_step_hyp_47116, h_step_hyp_13264]
          linarith [log_abs_le_lem_158 k R H]
  have coeff_ne_zero_of_val_lem : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le coeff_ne_zero_of_val_lem (f := fun a => (L : ℝ) * f a)
    (g := fun _ => WittSubspaceNs134) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs1468

theorem abs_le_lem_1002 (e : ℕ) (k : Unit) (i : Fin e) : (WittSubspaceNs806.ev 0 e k i).natAbs ≤ 1 := by
  rw [WittSubspaceNs806.witt_subspace_eq_lem_2214]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end CoreArithmeticNs1468

theorem core_arithmetic_eq_lem_25426 : ∀ (_ : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594), IsCoreArithmeticLePred152 := by
  intro h_step_hyp_54660 A e S hS
  have h := h_step_hyp_54660 A (WittSubspaceNs806.ev 0 e) S 1 hS one_ne_zero (CoreArithmeticNs1468.abs_le_lem_1002 e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs1698

theorem witt_subspace_eq_lem_1248 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem matrix_linear_eq_zero_of_coprime_lem_2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem core_arithmetic_le_lem_5886 (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (matrixDef_770 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [matrixDef_770, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem witt_subspace_eq_lem_2818 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ}
    (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 A.F (matrixDef_770 p (j + 1))) =
      (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    show ((E.PolynomialRingsNs1248 : ℤ) - ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
      rw [show (E.PolynomialRingsNs1248 : ℝ) - j = (((E.PolynomialRingsNs1248 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 hp, hidx]
  exact congrArg (fun t => (E.polynomialRingsDef_1168 (j + 1)).map t) (matrix_linear_eq_lem_11462 (Int.castRingHom A.F) p (j + 1))

end CoreArithmeticNs1698

open CoreArithmeticNs1698 in
theorem core_arithmetic_eq_lem_13858 : ∀ (_ : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594), IsCoprimeLePred4 := by
  intro h_step_hyp_54660 A k E p j hcop hp hj
  have pos := matrix_linear_eq_zero_of_coprime_lem_2 hcop
  have K := h_step_hyp_54660 A (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (witt_subspace_eq_lem_1248 A E (j + 1)) (pow_ne_zero j (by omega)) (core_arithmetic_le_lem_5886 p j)
  rw [witt_subspace_eq_lem_2818 A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : coreArithmeticDef_2634 (j + 1 + 1) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := mono_abs_le_lem_30 (by omega)
  have h₀ := combinatorics_graph_le_lem_294 (4 * E.PolynomialRingsNs1248 + 1)
  have hK : combinatorics_graph_le_lem_16 A (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j)) * (j * ht p) + 2 * coreArithmeticDef_2634
          (j + 1 + 1) := by
    unfold combinatorics_graph_le_lem_16
    rw [ht, witt_subspace_eq_lem_2818 A E hp j]
    exact K
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs744
open Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

theorem witt_subspace_le_lem_802 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem witt_subspace_le_lem_202 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (ConvexMeasureNs2026.IsMatrixLtPred16 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold ConvexMeasureNs2026.IsMatrixLtPred16
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := witt_subspace_le_lem_802 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem witt_subspace_le_lem_64 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (ConvexMeasureNs2026.IsMatrixLePred20 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold ConvexMeasureNs2026.IsMatrixLePred20
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := witt_subspace_le_lem_802 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : ConvexMeasureReductionNs) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 A.F (s * t) =
    matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrix_eq_lem_750 [DecidableEq ι] (q : ℤ) : matrixMatrixDef_262 A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem witt_subspace_eq_of_matrix_lem_34 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matrixMatrixDef_262 A.F l)).map (matrixMatrixDef_262 A.F t) = S := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_312, h, matrix_eq_lem_750,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_inj_lem_78 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matrixMatrixDef_262 A.F l) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← matrix_eq_lem_312, h, matrix_eq_lem_750,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Int.cast_ne_zero.2 hq).isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq,
        CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem witt_subspace_le_of_matrix_lem_38 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matrixMatrixDef_262 A.F l) ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← CoreArithmeticNs2648.core_arithmetic_eq_of_matrix_lem_658, ← matrix_eq_lem_312,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matrixMatrixDef_262 A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
  exact le_top

theorem padic_val_le_of_matrix_prime_lem [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F l))) :
    padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 S ≤ (A.B.matrixMatrixPrimeDef ℓ t (S.map (matrixMatrixDef_262 A.F l))).toReal := by
  have coeff_ne_zero_of_val_lem : A.B.matrixMatrixPrimeDef ℓ t (S.map (matrixMatrixDef_262 A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have polynomial_rings_eq_lem_5442 : (S.map (matrixMatrixDef_262 A.F l)).map (matrixMatrixDef_262 A.F s) = S := by
    simpa using witt_subspace_eq_of_matrix_lem_34 A one_ne_zero (by rw [hs, one_smul]) S
  have e := core_arithmetic_eq_lem_11914 core_arithmetic_eq_lem_7866 A ℓ t (q • s) (S.map (matrixMatrixDef_262 A.F l)) (witt_subspace_le_of_matrix_lem_38 A h hs S)
  rw [e, witt_subspace_eq_lem_2486 core_arithmetic_eq_lem_7866 A ℓ q s _ hq, polynomial_rings_eq_lem_5442] at coeff_ne_zero_of_val_lem ⊢
  rw [ENNReal.toReal_add (fun h' => coeff_ne_zero_of_val_lem (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem log_abs_le_of_matrix_lem [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F l))) :
    ConvexMeasureNs826.matrixLinearDef_900 S * Real.log |(q : ℝ)| ≤ A.B.tau_2 t (S.map (matrixMatrixDef_262 A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ t (S.map (matrixMatrixDef_262 A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((padic_val_has_sum_log_eq_lem q).mul_left (ConvexMeasureNs826.matrixLinearDef_900 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padic_val_le_of_matrix_prime_lem A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem witt_subspace_le_lem_514 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem tot_deg_le_of_mvpoly_poly_lem_164 (h_step_hyp_54660 : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) :
    A.dg.deg (S.map (matrixMatrixDef_262 A.F l)) ≤ A.dg.deg S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (c.natAbs : ℝ) + 2 * coreArithmeticDef_2634
        (2 * e + 1) := by
  have hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F l)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_step_hyp_54660 A t (S.map (matrixMatrixDef_262 A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [core_arithmetic_eq_of_inj_lem_78 A hq h, witt_subspace_eq_of_matrix_lem_34 A hq h, (core_arithmetic_eq_lem_13562 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := log_abs_le_of_matrix_lem A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := witt_subspace_le_lem_514 e (L := ConvexMeasureNs826.matrixLinearDef_900 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 S ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end WittSubspaceNs744

open WittSubspaceNs744 in
theorem witt_subspace_eq_lem_3530 : ∀ (_ : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594), IsCoprimeLePred := by
  intro h_step_hyp_54660 A p e S hcop hS
  obtain ⟨s, hs⟩ := ConvexMeasureNs2026.matrix_eq_of_coprime_lem_2 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := tot_deg_le_of_mvpoly_poly_lem_164 A h_step_hyp_54660 hc hs (ConvexMeasureNs2026.matrix_abs_exists_lem_28 _ _ e)
      (witt_subspace_le_lem_202 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := tot_deg_le_of_mvpoly_poly_lem_164 A h_step_hyp_54660 hc hs (ConvexMeasureNs2026.matrix_abs_exists_lem _ _ e)
      (witt_subspace_le_lem_64 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end
