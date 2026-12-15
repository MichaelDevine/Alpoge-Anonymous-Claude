module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs58CombinatoricsGraphNs478
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMemPart2
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3
public import Proofs.PolynomialRings.CoreArithmeticNs58Bounded2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex

variable {g M : ℕ}

private def combinatoricsGraphDef_86 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def combinatoricsGraphDef_538 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (p : matrixDef_580 g) : ℤ :=
  combinatoricsGraphDef_86 M c n p.1.1 * combinatoricsGraphDef_86 M c n p.1.2

private def cardSumDef_12 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  matrixDef_272 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    matrixLinearDef_1310 M ^ (8 * ∑ j, combinatoricsGraphDef_86 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem card_eq_lem_342 (g : ℕ) : Fintype.card (matrixDef_580 g) = finrankDef_26 g := by
  rw [finrankDef_26, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem combinatorics_graph_eq_lem_5528 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    (combinatoricsGraphDef_86 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [combinatoricsGraphDef_86]
  push_cast
  field_simp

private theorem combinatorics_graph_prop_lem_1092 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ArtinGaloisNs900 (combinatoricsGraphDef_538 M c n) := by
  intro p
  simp only [combinatoricsGraphDef_538, artinGaloisDef_1484, abs_mul]
  have h := two_mul_le_add_sq |combinatoricsGraphDef_86 M c n p.1.1| |combinatoricsGraphDef_86 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem combinatorics_graph_eq_lem_5044 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    combinatoricsGraphDef_538 M c n (artinGaloisDef_1484 j) = combinatoricsGraphDef_86 M c n j * combinatoricsGraphDef_86 M c n j :=
  rfl

private theorem combinatorics_graph_le_lem_2552 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    combinatoricsGraphDef_86 M c n j * combinatoricsGraphDef_86 M c n j ≤ sumDef_322 (combinatoricsGraphDef_538 M c n) :=
  Finset.single_le_sum (f := fun i => combinatoricsGraphDef_86 M c n i * combinatoricsGraphDef_86 M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem abs_le_lem_2356 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (B : ℕ) :
    {n : Fin g → ℤ | sumDef_322 (combinatoricsGraphDef_538 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : sumDef_322 (combinatoricsGraphDef_538 M c n) ≤ B := hn
  have hj : ∀ j, combinatoricsGraphDef_86 M c n j * combinatoricsGraphDef_86 M c n j ≤ B := fun j =>
    (combinatorics_graph_le_lem_2552 M c n j).trans hn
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

private theorem combinatorics_graph_eq_lem_4424 (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M)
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

private theorem has_sum_norm_eq_lem (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M)
    (x : absDef_104 g) :
    HasSum (fun n => cardSumDef_12 s M c n * sumDef_284 M 0 (combinatoricsGraphDef_538 M c n) x.1) ((combinatoricsGraphDef_456 s M c).1 x) ∧
      Summable fun n => ‖cardSumDef_12 s M c n * sumDef_284 M 0 (combinatoricsGraphDef_538 M c n) x.1‖ := by
  have hs := norm_eq_of_matrix_lem_6 s (τ := matrixDef_182 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [combinatorics_graph_eq_lem_4424 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem combinatorics_graph_eq_lem_220 (hM : 0 < M) (e : ℤ) :
    matrixLinearDef_1310 M ^ e = matrixLinearDef_1310 M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : matrixLinearDef_1310 M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem abs_eq_lem_990 {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem card_le_lem_848 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (S : Finset (Fin g → ℤ))
    (m : matrixDef_580 g → ℤ) : (S.filter fun n => combinatoricsGraphDef_538 M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ combinatoricsGraphDef_86 M c n j))
    (s := S.filter fun n => combinatoricsGraphDef_538 M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : combinatoricsGraphDef_86 M c n j * combinatoricsGraphDef_86 M c n j = combinatoricsGraphDef_86 M c n' j * combinatoricsGraphDef_86 M c n' j := by
      rw [← combinatorics_graph_eq_lem_5044, ← combinatorics_graph_eq_lem_5044, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := abs_eq_lem_990 hsq hs
    simp only [combinatoricsGraphDef_86] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem combinatorics_graph_prop_of_has_sum_norm_lem (hM : 0 < M) (c : CoreArithmeticNs3768 g M) {d K E : ℕ} {F : combinatoricsGraphDef_64 g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * matrixLinearDef_1310 M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((sumDef_322 (combinatoricsGraphDef_538 M c n)).toNat + 1) ^ E)
    (hF : ∀ x : absDef_104 g, HasSum (fun n => a n * sumDef_284 M d (combinatoricsGraphDef_538 M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * sumDef_284 M d (combinatoricsGraphDef_538 M c n) x.1‖)
    (hd : WittSubspaceNs1122 d F) : CombinatoricsGraphNs478 M d (2 ^ g * K) E F := by
  classical
  have hm := combinatorics_graph_prop_lem_1092 M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ sumDef_322 (combinatoricsGraphDef_538 M c n) ≤ B}.Finite :=
    fun D B => (abs_le_lem_2356 hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, combinatoricsGraphDef_538 M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [sum_eq_of_has_sum_norm_lem (d := fun _ => d) hM hm hfin hF]
  set S := (abs_le_lem_2356 hM c (sumDef_322 m).toNat).toFinset.filter
    (fun n => combinatoricsGraphDef_538 M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ combinatoricsGraphDef_538 M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show sumDef_322 (combinatoricsGraphDef_538 M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * matrixLinearDef_1310 M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * matrixLinearDef_1310 M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, combinatorics_graph_eq_lem_220 hM]
  · have hcard := card_le_lem_848 hM c
      (abs_le_lem_2356 hM c (sumDef_322 m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((sumDef_322 m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((sumDef_322 m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((sumDef_322 m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem abs_le_lem_788 (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    |combinatoricsGraphDef_86 M c n j| ≤ ((sumDef_322 (combinatoricsGraphDef_538 M c n)).toNat : ℤ) + 1 := by
  have h1 := combinatorics_graph_le_lem_2552 M c n j
  have h2 := Int.self_le_toNat (sumDef_322 (combinatoricsGraphDef_538 M c n))
  have h3 : |combinatoricsGraphDef_86 M c n j| ≤ combinatoricsGraphDef_86 M c n j * combinatoricsGraphDef_86 M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (combinatoricsGraphDef_86 M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem combinatorics_graph_prop_lem_1176 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (j : Fin g) :
    CombinatoricsGraphNs478 M 0 (2 ^ g * 1) 1 ((M : ℂ) • combinatoricsGraphDef_456 {j} M c) := by
  refine combinatorics_graph_prop_of_has_sum_norm_lem hM c (fun n => (M : ℂ) * cardSumDef_12 {j} M c n) (fun n => combinatoricsGraphDef_86 M c n j)
    (fun n => 8 * ∑ i, combinatoricsGraphDef_86 M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [cardSumDef_12, matrixDef_272, Multiset.map_singleton, Multiset.prod_singleton]
    rw [combinatorics_graph_eq_lem_5528 hM]
    ring
  · simpa using abs_le_lem_788 c n j
  · obtain ⟨h1, h2⟩ := has_sum_norm_eq_lem hM {j} c x
    have core_arithmetic_eq_lem_15176 : ((M : ℂ) • combinatoricsGraphDef_456 {j} M c).1 x = M * (combinatoricsGraphDef_456 {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [core_arithmetic_eq_lem_15176]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * matrixDef_900 {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem combinatorics_graph_eq_lem_1360 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) : CombinatoricsGraphNs478 M 1 (2 ^ g) 0 (matrixSumMatrixDef_10 M c) := by
  have h := combinatorics_graph_prop_of_has_sum_norm_lem (d := 1) (K := 1) (E := 0) (F := matrixSumMatrixDef_10 M c) hM c (cardSumDef_12 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, combinatoricsGraphDef_86 M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [cardSumDef_12, matrixDef_272]) (fun n => by simp) (fun x => ?_)
    (matrix_linear_eq_lem_3666 M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := has_sum_norm_eq_lem hM 0 c x
    have core_arithmetic_eq_lem_15176 : (matrixSumMatrixDef_10 M c).1 x = x.1 none * (combinatoricsGraphDef_456 0 M c).1 x := rfl
    have ht : ∀ n, cardSumDef_12 0 M c n * sumDef_284 M 1 (combinatoricsGraphDef_538 M c n) x.1 =
        x.1 none * (cardSumDef_12 0 M c n * sumDef_284 M 0 (combinatoricsGraphDef_538 M c n) x.1) := fun n => by
      simp only [sumDef_284, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [core_arithmetic_eq_lem_15176]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem combinatorics_graph_prop_lem_558 (hM : 0 < M) (E : Fin g → CoreArithmeticNs3768 g M) :
    CombinatoricsGraphNs478 M (g + 2) (polynomialRingsDef_658 g) (polynomialRingsDef_820 g) (((M : ℂ) ^ g) • matrixDetDef_70 M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (combinatoricsGraphDef_64 g) := Matrix.of fun i j => combinatoricsGraphDef_456 {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • matrixDetDef_70 M E = combinatoricsGraphDef_670 g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have diff_det_eq_of_matrix_lem_6 : CombinatoricsGraphNs478 M 0 (g.factorial * (2 ^ finrankDef_26 g * (2 ^ g * 1)) ^ g) (g * (1 + finrankDef_26 g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := sum_mem_lem_70 (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + finrankDef_26 g)) (H := fun _ => (2 ^ finrankDef_26 g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := card_sum_prod_mem_lem_4 hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => combinatorics_graph_prop_lem_1176 hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, card_eq_lem_342] at hp
      have hz := hp.combinatorics_graph_prop_lem (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have mvpoly_poly_tot_deg_le_lem_206 := ((combinatorics_graph_eq_lem_3466 (g := g) hM).pow hM (g + 2)).mul hM diff_det_eq_of_matrix_lem_6
  rw [card_eq_lem_342] at mvpoly_poly_tot_deg_le_lem_206
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at mvpoly_poly_tot_deg_le_lem_206
  rw [heq]
  refine mvpoly_poly_tot_deg_le_lem_206.mono ?_ ?_
  · rw [polynomialRingsDef_658]
    have h1 : 2 ^ finrankDef_26 g * (2 ^ finrankDef_26 g * 1) ^ (g + 2) * (g.factorial * (2 ^ finrankDef_26 g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (finrankDef_26 g + finrankDef_26 g * (g + 2) + (finrankDef_26 g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [polynomialRingsDef_820]
    nlinarith [Nat.zero_le (g * finrankDef_26 g)]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
