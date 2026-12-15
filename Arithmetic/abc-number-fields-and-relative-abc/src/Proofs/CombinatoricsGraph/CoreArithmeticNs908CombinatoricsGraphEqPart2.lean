import Proofs.CoreArithmetic.CoreArithmeticNs908AbelianHeightsExistsPart2

section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062

theorem combinatorics_graph_eq_lem_2896 : IsCoreArithmeticLePred400 := by
  intro A d U U' hU hU'
  have sup := d.matrix_card_le_lem_2 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (MatrixLinearNs110.convex_measure_eq_lem_6516 hU hU')
  have hi := d.nonpos _ (MatrixLinearNs110.convex_measure_eq_lem_690 hU hU')
  unfold logPrimeAbsDef
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem abs_eq_lem_750 : IsMatrixLinearEqPred1568 := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨coreArithmeticDef_1110, ha⟩ := hx
    refine ⟨coreArithmeticDef_1110, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wittSubspaceDef_1018, matrix_exists_lem_224⟩ := ih hx.1
    obtain ⟨wz, mvpoly_poly_tot_deg_le_lem_236⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wittSubspaceDef_1018 wz
    refine ⟨MatrixLinearNs110.convex_measure_eq_lem_6516 wittSubspaceDef_1018 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((absPrimeAbsDef y + absPrimeAbsDef z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wittSubspaceDef_1018, matrix_exists_lem_224⟩ := ih hx.1
    obtain ⟨wz, mvpoly_poly_tot_deg_le_lem_236⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wittSubspaceDef_1018 wz
    refine ⟨MatrixLinearNs110.convex_measure_eq_lem_690 wittSubspaceDef_1018 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((absPrimeAbsDef y + absPrimeAbsDef z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_prime_le_lem (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem log_le_of_prime_lem_6 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_prime_le_lem P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (log_prime_le_lem P))

theorem log_lt_lem_30 : PolynomialRingsNs526 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (log_le_of_prime_lem_6 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => log_le_of_prime_lem_6 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (log_prime_le_lem P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem log_lt_lem_28 : IsLogPrimeCardExistsPred6 := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => log_le_of_prime_lem_6 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_prime_le_lem P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem abs_exists_lem_58 {α : Type} {q : α → Prop} : ∀ {x : ArtinGaloisJoinNs α}, x.CoreArithmeticNs186 q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => abs_exists_lem_58 (x := x) h.1
  | .inf x _, h => abs_exists_lem_58 (x := x) h.1

private theorem log_prime_card_le_lem_10 (h_step_hyp_19976 : PolynomialRingsNs526) (hI : IsCoreArithmeticLePred400) (hW : CoreArithmeticNs1616) (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a))) (hN : (absPrimeAbsDef x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((absPrimeAbsDef x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → IsPrimeAbsPropPred2 A P f x ≤ ((absPrimeAbsDef x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((absPrimeAbsDef (ArtinGaloisJoinNs.sup y z) : ℕ) : ℝ) = absPrimeAbsDef y + absPrimeAbsDef z := by
      change ((absPrimeAbsDef y + absPrimeAbsDef z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (absPrimeAbsDef y : ℝ) + absPrimeAbsDef z ≤ N := en ▸ hN
    have h_le_hyp_13566 : (0 : ℝ) ≤ absPrimeAbsDef y := Nat.cast_nonneg _
    have combinatorics_graph_eq_lem_4836 : (0 : ℝ) ≤ absPrimeAbsDef z := Nat.cast_nonneg _
    obtain ⟨h_step_hyp_4274, h_step_hyp_22250, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨MatrixLinearNs1892, h_step_hyp_42790, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wittSubspaceDef_1018, matrix_exists_lem_224⟩ := hW A d α f D y hx.1
    obtain ⟨wz, mvpoly_poly_tot_deg_le_lem_236⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wittSubspaceDef_1018 wz
    unfold logPrimeAbsDef at hi
    have h_eq_hyp_3928 : ((absPrimeAbsDef y : ℝ) + absPrimeAbsDef z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨IsCoreArithmeticPropPred2, h_step_hyp_1302, ho⟩ := h_step_hyp_19976 (fun P => A.matrixPrimeDef_8 P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (CoreArithmeticNs3746.log_prime_eq_lem_2 d wittSubspaceDef_1018 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_step_hyp_4274 ∪ MatrixLinearNs1892 ∪ IsCoreArithmeticPropPred2, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_step_hyp_4274 ∪ MatrixLinearNs1892) IsCoreArithmeticPropPred2
      have c2 := Finset.card_union_le h_step_hyp_4274 MatrixLinearNs1892
      have hc : ((h_step_hyp_4274 ∪ MatrixLinearNs1892 ∪ IsCoreArithmeticPropPred2).card : ℝ) ≤ h_step_hyp_4274.card + MatrixLinearNs1892.card + IsCoreArithmeticPropPred2.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have matrix_linear_eq_lem_9940 : A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change IsPrimeAbsPropPred2 A P f y + IsPrimeAbsPropPred2 A P f z + A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((absPrimeAbsDef (ArtinGaloisJoinNs.inf y z) : ℕ) : ℝ) = absPrimeAbsDef y + absPrimeAbsDef z := by
      change ((absPrimeAbsDef y + absPrimeAbsDef z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (absPrimeAbsDef y : ℝ) + absPrimeAbsDef z ≤ N := en ▸ hN
    have h_le_hyp_13566 : (0 : ℝ) ≤ absPrimeAbsDef y := Nat.cast_nonneg _
    have combinatorics_graph_eq_lem_4836 : (0 : ℝ) ≤ absPrimeAbsDef z := Nat.cast_nonneg _
    obtain ⟨h_step_hyp_4274, h_step_hyp_22250, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨MatrixLinearNs1892, h_step_hyp_42790, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wittSubspaceDef_1018, matrix_exists_lem_224⟩ := hW A d α f D y hx.1
    obtain ⟨wz, mvpoly_poly_tot_deg_le_lem_236⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wittSubspaceDef_1018 wz
    unfold logPrimeAbsDef at hi
    have h_eq_hyp_3928 : ((absPrimeAbsDef y : ℝ) + absPrimeAbsDef z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨IsCoreArithmeticPropPred2, h_step_hyp_1302, ho⟩ := h_step_hyp_19976 (fun P => A.matrixPrimeDef_8 P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (CoreArithmeticNs3746.log_prime_eq_lem_2 d wittSubspaceDef_1018 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_step_hyp_4274 ∪ MatrixLinearNs1892 ∪ IsCoreArithmeticPropPred2, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_step_hyp_4274 ∪ MatrixLinearNs1892) IsCoreArithmeticPropPred2
      have c2 := Finset.card_union_le h_step_hyp_4274 MatrixLinearNs1892
      have hc : ((h_step_hyp_4274 ∪ MatrixLinearNs1892 ∪ IsCoreArithmeticPropPred2).card : ℝ) ≤ h_step_hyp_4274.card + MatrixLinearNs1892.card + IsCoreArithmeticPropPred2.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have matrix_linear_eq_lem_9940 : A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change IsPrimeAbsPropPred2 A P f y + IsPrimeAbsPropPred2 A P f z + A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem combinatorics_graph_eq_lem_1998 : IsCoreArithmeticEqPred1496 := by
  intro h_step_hyp_19976 hI hW A d α f D η x hx hη
  obtain ⟨a, coreArithmeticDef_1110, ha⟩ := abs_exists_lem_58 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ coreArithmeticDef_1110]
  obtain ⟨B, hB, hP⟩ := log_prime_card_le_lem_10 h_step_hyp_19976 hI hW A d f D η (absPrimeAbsDef x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ absPrimeAbsDef x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (absPrimeAbsDef x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end Arithmetic2.E.CoreArithmeticNs908
