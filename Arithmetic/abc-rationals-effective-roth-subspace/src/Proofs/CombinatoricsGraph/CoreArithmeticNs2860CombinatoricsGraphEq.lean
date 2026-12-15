import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSum28
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682

namespace ExplicitBounds.CoreArithmeticNs2860
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062

theorem combinatorics_graph_eq_lem_1374 : IsCoreArithmeticLePred34 := by
  intro A d U U' hU hU'
  have h := d.matrix_card_le_lem_2 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (MatrixLinearNs110.convex_measure_eq_lem_6516 hU hU')
  have hi := d.nonpos _ (MatrixLinearNs110.convex_measure_eq_lem_690 hU hU')
  have h0 : 0 ≤ logPrimeAbsDef_2 A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold logPrimeAbsDef_2 at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem abs_eq_lem_1056 : IsCoreArithmeticLePred78 := by
  intro A d α f D x hx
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
    obtain ⟨-, -, h, -⟩ := combinatorics_graph_eq_lem_1374 A d _ _ wittSubspaceDef_1018 wz
    refine ⟨MatrixLinearNs110.convex_measure_eq_lem_6516 wittSubspaceDef_1018 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((absPrimeAbsDef_2 y + absPrimeAbsDef_2 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wittSubspaceDef_1018, matrix_exists_lem_224⟩ := ih hx.1
    obtain ⟨wz, mvpoly_poly_tot_deg_le_lem_236⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := combinatorics_graph_eq_lem_1374 A d _ _ wittSubspaceDef_1018 wz
    refine ⟨MatrixLinearNs110.convex_measure_eq_lem_690 wittSubspaceDef_1018 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((absPrimeAbsDef_2 y + absPrimeAbsDef_2 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_prime_le_lem (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem log_le_of_prime_lem_6 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_prime_le_lem P) h.le hη.le (Real.log_natCast_nonneg _)

theorem log_lt_lem_26 : IsLogPrimeCardExistsPred := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => log_le_of_prime_lem_6 hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem log_lt_lem_2 : IsLogPrimeCardExistsPred8 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (log_le_of_prime_lem_6 hη P hP)
  obtain ⟨B, -, hB, hP⟩ := log_lt_lem_26 hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P h_le_hyp_15198 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) h_le_hyp_15198) h⟩

private theorem abs_exists_lem_58 {α : Type} {q : α → Prop} : ∀ {x : ArtinGaloisJoinNs α}, x.CoreArithmeticNs186 q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => abs_exists_lem_58 (x := x) h.1
  | .inf x _, h => abs_exists_lem_58 (x := x) h.1

private theorem combinatorics_graph_prop_of_log_prime_lem (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : ArtinGaloisJoinNs α)
    (hy : y.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((absPrimeAbsDef_2 y + absPrimeAbsDef_2 z : ℕ) : ℝ) ≤ N)
    (ihy : (absPrimeAbsDef_2 y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((absPrimeAbsDef_2 y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → IsPrimeAbsPropPred A P f y ≤ ((absPrimeAbsDef_2 y : ℝ) - 1) * η)
    (ihz : (absPrimeAbsDef_2 z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((absPrimeAbsDef_2 z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → IsPrimeAbsPropPred A P f z ≤ ((absPrimeAbsDef_2 z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((absPrimeAbsDef_2 y + absPrimeAbsDef_2 z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → IsPrimeAbsPropPred A P f y + IsPrimeAbsPropPred A P f z +
        A.matrixPrimeDef_8 P (y.eval f) (z.eval f) ≤ (((absPrimeAbsDef_2 y + absPrimeAbsDef_2 z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ absPrimeAbsDef_2 y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ absPrimeAbsDef_2 z := Nat.cast_nonneg _
  obtain ⟨h_step_hyp_4274, h_step_hyp_22250, hy'⟩ := ihy (by linarith)
  obtain ⟨MatrixLinearNs1892, h_step_hyp_42790, hz'⟩ := ihz (by linarith)
  obtain ⟨wittSubspaceDef_1018, matrix_exists_lem_224⟩ := abs_eq_lem_1056 A d α f D y hy
  obtain ⟨wz, mvpoly_poly_tot_deg_le_lem_236⟩ := abs_eq_lem_1056 A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := combinatorics_graph_eq_lem_1374 A d _ _ wittSubspaceDef_1018 wz
  have h_eq_hyp_3928 := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨IsCoreArithmeticPropPred2, h_step_hyp_1302, ho⟩ := log_lt_lem_2 (fun P => A.matrixPrimeDef_8 P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (CoreArithmeticNs3746.log_prime_eq_lem_2 d wittSubspaceDef_1018 wz)
    (by unfold logPrimeAbsDef_2 at hi; linarith) hη
  refine ⟨h_step_hyp_4274 ∪ MatrixLinearNs1892 ∪ IsCoreArithmeticPropPred2, ?_, fun P hP => ?_⟩
  · have hc : ((h_step_hyp_4274 ∪ MatrixLinearNs1892 ∪ IsCoreArithmeticPropPred2).card : ℝ) ≤ h_step_hyp_4274.card + MatrixLinearNs1892.card + IsCoreArithmeticPropPred2.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem log_prime_card_le_lem_6 (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a))) (hN : (absPrimeAbsDef_2 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((absPrimeAbsDef_2 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → IsPrimeAbsPropPred A P f x ≤ ((absPrimeAbsDef_2 x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [absPrimeAbsDef_2], fun P _ => by simp [absPrimeAbsDef_2, IsPrimeAbsPropPred]⟩
  | sup y z ih ih' =>
    exact combinatorics_graph_prop_of_log_prime_lem A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact combinatorics_graph_prop_of_log_prime_lem A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem combinatorics_graph_eq_lem_1034 : IsLogPrimeCardExistsPred10 := by
  intro A d α f D η x hx hη
  obtain ⟨a, coreArithmeticDef_1110, ha⟩ := abs_exists_lem_58 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ coreArithmeticDef_1110]
  obtain ⟨B, hB, hP⟩ :=
    log_prime_card_le_lem_6 A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ absPrimeAbsDef_2 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (absPrimeAbsDef_2 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end ExplicitBounds.CoreArithmeticNs2860
