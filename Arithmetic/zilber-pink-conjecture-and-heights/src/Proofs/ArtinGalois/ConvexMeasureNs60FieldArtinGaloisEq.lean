module
public import Proofs.CoreArithmetic.CoreArithmeticNs570CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticWeightsNsWeightsCoreArithmetic3872

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

section Field
variable {k : Type} [Field k]

theorem artin_galois_eq_of_coprime_lem_2 {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (core_arithmetic_eq_lem_15176 : convexMeasureDef_430 v f g = 0 ∨ valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) ≠ 0) : coeffDef_78 f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (natDegDef_16 f g) = 0 := by
      rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
      · simp only [CoreArithmeticNs570.combinatorics_graph_eq_lem_6290] at core_arithmetic_eq_lem_15176
        simp [core_arithmetic_eq_lem_15176]
      · simp only [CoreArithmeticNs570.combinatorics_graph_eq_lem_6290, CoreArithmeticNs570.nat_deg_eq_lem_32] at core_arithmetic_eq_lem_15176
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [coeffDef_78, artin_galois_eq_lem_56, hf]
  | coe v =>
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : g.eval v - v * f.eval v = 0 := by
      rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
      · simp only [CoreArithmeticNs570.nat_deg_eq_lem_40] at core_arithmetic_eq_lem_15176
        have := congrArg (Polynomial.eval v) core_arithmetic_eq_lem_15176
        simpa using this
      · simp only [CoreArithmeticNs570.nat_deg_eq_lem_40, CoreArithmeticNs570.nat_deg_le_lem_122] at core_arithmetic_eq_lem_15176
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro core_arithmetic_eq_zero_lem_46
      have hg0 : g.eval v = 0 := by rw [core_arithmetic_eq_zero_lem_46, mul_zero, sub_zero] at witt_subspace_prop_of_mvpoly_poly_lem_138; exact witt_subspace_prop_of_mvpoly_poly_lem_138
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [core_arithmetic_eq_zero_lem_46, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp witt_subspace_prop_of_mvpoly_poly_lem_138
    have hl : coeffDef_78 f g (v : OnePoint k) = artin_galois_eq_lem_56 (f.eval v) (g.eval v) := rfl
    rw [hl, artin_galois_eq_lem_56, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem artin_galois_eq_of_coprime_lem_12 {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (core_arithmetic_eq_lem_15176 : coeffDef_78 f g v ≠ v) : convex_measure_eq_lem_1400 a v v f g = -(a : ℤ) := by
  have h0 : convexMeasureDef_430 v f g ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (artin_galois_eq_of_coprime_lem_2 h (Or.inl h0))
  have h1 : valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) = 0 := by
    by_contra h1
    exact core_arithmetic_eq_lem_15176 (artin_galois_eq_of_coprime_lem_2 h (Or.inr h1))
  rw [CoreArithmeticNs570.combinatorics_graph_eq_lem_4130 a v v h0, h1]
  omega

open Classical in
theorem sum_ne_of_coprime_lem (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    convexMeasureDef_200 a N f g ≤ ∑ v ∈ N with coeffDef_78 f g v = v, (a v : ℤ) - ∑ v ∈ N with coeffDef_78 f g v ≠ v, (a v : ℤ) -
      2 * natDegDef_16 f g := by
  unfold convexMeasureDef_200 sumDef_72
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => coeffDef_78 f g v = v)]
  have h1 : ∑ v ∈ N with coeffDef_78 f g v = v, convex_measure_eq_lem_1400 (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with coeffDef_78 f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => CoreArithmeticNs570.coprime_card_eq_zero_lem _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ coeffDef_78 f g v = v, convex_measure_eq_lem_1400 (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ coeffDef_78 f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => artin_galois_eq_of_coprime_lem_12 h (a v) (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem card_le_of_coprime_lem_2 (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => coeffDef_78 f g v = v).card ≤ natDegDef_16 f g + 1 := by
  set D := natDegDef_16 f g with h_step_hyp_8568
  set q := g - f * X with hq
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := sub_ne_zero.mpr hX
  have h_nat_deg_hyp_6 := CoreArithmeticNs570.nat_deg_le_lem_150 f g
  have h_mem_hyp_16 := CoreArithmeticNs570.coeff_nat_deg_le_lem_52 f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have h_le_hyp_12776 : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have matrix_linear_le_lem_796 : ∀ v ∈ N.filter fun v => coeffDef_78 f g v = v, 1 ≤ valPrimeSpectrumDef_6 v (D + 1) q := by
    intro v core_arithmetic_eq_lem_15176
    have hfix := (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : coeffDef_78 f g OnePoint.infty = artin_galois_eq_lem_56 (f.coeff D) (g.coeff D) := rfl
        rw [hl, artin_galois_eq_lem_56, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have h_nat_deg_le_hyp_30 : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with h_step_hyp_43588 | h_step_hyp_43588
        · rw [hcoeff M (by omega), ← h_step_hyp_43588, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [CoreArithmeticNs570.nat_deg_eq_lem_32]
      omega
    | coe v =>
      have hl : coeffDef_78 f g (v : OnePoint k) = artin_galois_eq_lem_56 (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro core_arithmetic_eq_zero_lem_46
        rw [hl, artin_galois_eq_lem_56, if_pos core_arithmetic_eq_zero_lem_46] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, artin_galois_eq_lem_56, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [CoreArithmeticNs570.nat_deg_le_lem_122]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos polynomial_rings_eq_lem_1442).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => coeffDef_78 f g v = v).card
      = ∑ v ∈ N.filter (fun v => coeffDef_78 f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => coeffDef_78 f g v = v), valPrimeSpectrumDef_6 v (D + 1) q := Finset.sum_le_sum matrix_linear_le_lem_796
    _ ≤ D + 1 := CoreArithmeticNs570.sum_le_of_nat_deg_lem polynomial_rings_eq_lem_1442 h_le_hyp_12776 _

theorem coprime_ne_lem_2 {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := CoreArithmeticNs570.combinatorics_graph_eq_of_coprime_lem_4 h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem abs_zmod_eq_lem_2 (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem zmod_ne_zero_lem_98 (f g : (ZMod p)[X]) (i : ℕ) : coeffDef_78 (f ^ p ^ i) (g ^ p ^ i) = coeffDef_78 f g := by
  rw [abs_zmod_eq_lem_2, abs_zmod_eq_lem_2, CoreArithmeticWeightsNs.core_arithmetic_eq_of_zmod_lem_20]

private theorem artin_galois_le_of_zmod_lem_2 {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ natDegDef_16 f g := by
  have := CoreArithmeticNs570.nat_deg_le_lem_48 hW
  omega

theorem coprime_zmod_exists_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ natDegDef_16 f₀ g₀ ∧ natDegDef_16 f g = p ^ r * natDegDef_16 f₀ g₀ ∧ coeffDef_78 f g = coeffDef_78 f₀ g₀ ∧
      ∀ v, valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) = p ^ r * valPrimeSpectrumDef_6 v (natDegDef_16 f₀ g₀) (convexMeasureDef_430 v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := CoreArithmeticNs570.poly_eq_zero_of_mvpoly_lem_4 h hD
  have h1 := artin_galois_le_of_zmod_lem_2 hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, CoreArithmeticNs570.coprime_nat_deg_eq_zero_lem _ _ _, zmod_ne_zero_lem_98 _ _ _, ?_⟩
  intro v
  exact CoreArithmeticNs570.combinatorics_graph_eq_of_coprime_zmod_lem h₀ (by omega) r v

private theorem artin_galois_ne_zero_of_coprime_zmod_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0)
    (v : OnePoint (ZMod p)) : convexMeasureDef_430 v f g ≠ 0 :=
  fun hl => hD (CoreArithmeticNs570.combinatorics_graph_eq_zero_of_coprime_lem h hl)

theorem card_le_of_coprime_zmod_lem_2 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    convexMeasureDef_200 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := artin_galois_le_of_zmod_lem_2 hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have IsPolyCoeffNatDegLePred6 := CoreArithmeticNs570.coprime_nat_deg_eq_zero_lem f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : natDegDef_16 (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [IsPolyCoeffNatDegLePred6]; exact (Nat.mul_pos hpr (by omega)).ne'
  have h_step_hyp_3308 := CoreArithmeticNs570.card_sum_le_lem_130 hW N
  have h_abs_hyp_36 : ∀ v ∈ N, convex_measure_eq_lem_1400 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (valPrimeSpectrumDef_6 v (natDegDef_16 f₀ g₀) (convexMeasureDef_430 v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [CoreArithmeticNs570.combinatorics_graph_eq_lem_4130 _ _ _ (artin_galois_ne_zero_of_coprime_zmod_lem hFG hD v),
      CoreArithmeticNs570.combinatorics_graph_eq_of_coprime_zmod_lem h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (valPrimeSpectrumDef_6 v (natDegDef_16 f₀ g₀) (convexMeasureDef_430 v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold convexMeasureDef_200 sumDef_72
  have hsum := Finset.sum_le_sum h_abs_hyp_36
  rw [← Finset.mul_sum] at hsum
  have h_eq_hyp_4912 : (∑ v ∈ N, (valPrimeSpectrumDef_6 v (natDegDef_16 f₀ g₀) (convexMeasureDef_430 v f₀ g₀) : ℤ)) + 2 ≤ 2 * natDegDef_16 f₀ g₀ + N.card := by
    exact_mod_cast h_step_hyp_3308
  rw [IsPolyCoeffNatDegLePred6]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem sum_le_of_zmod_lem_8 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    convexMeasureDef_200 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * natDegDef_16 f₀ g₀ := by
  unfold convexMeasureDef_200 sumDef_72
  rw [CoreArithmeticNs570.coprime_nat_deg_eq_zero_lem]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    CoreArithmeticNs570.coprime_card_eq_zero_lem (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem sum_le_of_coprime_zmod_lem (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : natDegDef_16 f₀ g₀ = 1) :
    convexMeasureDef_200 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have IsPolyCoeffNatDegLePred6 : natDegDef_16 (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [CoreArithmeticNs570.coprime_nat_deg_eq_zero_lem, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : natDegDef_16 (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [IsPolyCoeffNatDegLePred6]; exact hpr.ne'
  unfold convexMeasureDef_200 sumDef_72
  rw [IsPolyCoeffNatDegLePred6]
  push_cast
  have h_abs_hyp_36 : ∀ v ∈ N, convex_measure_eq_lem_1400 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [CoreArithmeticNs570.combinatorics_graph_eq_lem_4130 _ _ _ (artin_galois_ne_zero_of_coprime_zmod_lem hFG hD v)]
    have ho := CoreArithmeticNs570.combinatorics_graph_le_of_coprime_lem_2 hFG hD v
    rw [IsPolyCoeffNatDegLePred6] at ho
    have ho' : (valPrimeSpectrumDef_6 v (p ^ r) (convexMeasureDef_430 v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [IsPolyCoeffNatDegLePred6]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum h_abs_hyp_36]

end Frobenius

end AnalyticZeroFree.ConvexMeasureNs60
