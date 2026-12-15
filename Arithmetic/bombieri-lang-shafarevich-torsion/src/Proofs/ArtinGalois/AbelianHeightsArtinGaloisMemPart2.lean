module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart50
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph102

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem artin_galois_mem_lem_192 (M : ℕ) : matrixLinearDef_1310 M ∈ artinGaloisDef_914 M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def combinatoricsGraphDef_86 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def combinatoricsGraphDef_538 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (p : matrixDef_580 g) : ℤ :=
  combinatoricsGraphDef_86 M c n p.1.1 * combinatoricsGraphDef_86 M c n p.1.2

private def cardSumDef_12 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  matrixDef_272 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    matrixLinearDef_1310 M ^ (8 * ∑ j, combinatoricsGraphDef_86 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem combinatorics_graph_eq_lem_5528 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    (combinatoricsGraphDef_86 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [combinatoricsGraphDef_86]
  push_cast
  field_simp

private theorem artin_galois_mem_lem_794 {M : ℕ} (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    cardSumDef_12 s M c n ∈ artinGaloisDef_914 M := by
  refine mul_mem ?_ (zpow_mem (artin_galois_mem_lem_192 M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [combinatorics_graph_eq_lem_5710]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem combinatorics_graph_prop_lem_1092 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ArtinGaloisNs900 (combinatoricsGraphDef_538 M c n) := by
  intro p
  simp only [combinatoricsGraphDef_538, artinGaloisDef_1484, abs_mul]
  have h := two_mul_le_add_sq |combinatoricsGraphDef_86 M c n p.1.1| |combinatoricsGraphDef_86 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem abs_le_lem_2356 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (B : ℕ) :
    {n : Fin g → ℤ | sumDef_322 (combinatoricsGraphDef_538 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : sumDef_322 (combinatoricsGraphDef_538 M c n) ≤ B := hn
  simp only [sumDef_322, combinatoricsGraphDef_538, artinGaloisDef_1484] at hn
  have hj : ∀ j, combinatoricsGraphDef_86 M c n j * combinatoricsGraphDef_86 M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => combinatoricsGraphDef_86 M c n i * combinatoricsGraphDef_86 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (combinatoricsGraphDef_86 M c n j)
    have h2 := Int.le_self_sq (-combinatoricsGraphDef_86 M c n j)
    simp only [combinatoricsGraphDef_86] at h h1 h2
    rcases le_or_gt 0 (n j) with core_arithmetic_le_lem_1142 | core_arithmetic_le_lem_1142
    · nlinarith [mul_le_mul_of_nonneg_right hM1 core_arithmetic_le_lem_1142]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 core_arithmetic_le_lem_1142.le]

private theorem combinatorics_graph_eq_lem_4424 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) (x : matrixDef_596 g → ℂ) :
    cardSumDef_12 s M c n * sumDef_284 M 0 (combinatoricsGraphDef_538 M c n) x =
      matrixDef_272 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        matrixDef_738 (matrixDef_182 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := combinatorics_graph_eq_lem_5528 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (combinatoricsGraphDef_538 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [combinatoricsGraphDef_538, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, combinatoricsGraphDef_86 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [cardSumDef_12, sumDef_284, matrixDef_738, matrixDef_182, sum_eq_lem_2342, pow_zero, one_mul,
    Complex.exp_add, matrixLinearDef_1310, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem artin_galois_prop_lem_2308 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) :
    ConvexMeasureNs942 (artinGaloisDef_914 M) M (combinatoricsGraphDef_456 s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, combinatoricsGraphDef_538 M c, cardSumDef_12 s M c, artin_galois_mem_lem_794 s c,
    combinatorics_graph_prop_lem_1092 M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact abs_le_lem_2356 hM c B
  · have hs := norm_eq_of_matrix_lem_6 s (τ := matrixDef_182 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [combinatorics_graph_eq_lem_4424 hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem artin_galois_prop_lem_3078 {M : ℕ} (hM : 0 < M) {F : combinatoricsGraphDef_64 g} (hF : F ∈ combinatoricsGraphDef_102 g M) :
    ConvexMeasureNs942 (artinGaloisDef_914 M) M F := by
  unfold combinatoricsGraphDef_102 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact artin_galois_prop_lem_3114 M (artin_galois_mem_lem_192 M)
    · exact artin_galois_eq_lem_5444 _ M
    · exact artin_galois_prop_lem_2308 hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (combinatoricsGraphDef_64 g) r = algebraMap ℂ (combinatoricsGraphDef_64 g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (combinatoricsGraphDef_64 g)) ((algebraMap ℂ (combinatoricsGraphDef_64 g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact artin_galois_prop_lem_3114 M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end Arithmetic2.AbelianHeights
