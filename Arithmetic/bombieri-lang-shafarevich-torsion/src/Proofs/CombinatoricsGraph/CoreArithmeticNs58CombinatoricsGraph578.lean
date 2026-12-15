module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs58CombinatoricsGraph86

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex

variable {g M : ℕ}

private def combinatoricsGraphDef_578 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def combinatoricsGraphDef_216 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (p : matrixDef_580 g) : ℤ :=
  combinatoricsGraphDef_578 M c n p.1.1 * combinatoricsGraphDef_578 M c n p.1.2

private def sumDef_364 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, combinatoricsGraphDef_578 M c n j * ((c.2 j : ℕ) : ℤ)

private def combinatoricsGraphDef_576 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => combinatoricsGraphDef_578 M c n j).prod

private def mvpolyPolyMvpolyDef_412 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  matrixDef_272 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * matrixLinearDef_1310 M ^ sumDef_364 M c n

private theorem combinatorics_graph_eq_lem_5978 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    (combinatoricsGraphDef_578 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [combinatoricsGraphDef_578]
  push_cast
  field_simp

private theorem combinatorics_graph_prop_lem_1008 (M : ℕ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ArtinGaloisNs900 (combinatoricsGraphDef_216 M c n) := by
  intro p
  simp only [combinatoricsGraphDef_216, artinGaloisDef_1484, abs_mul]
  have h := two_mul_le_add_sq |combinatoricsGraphDef_578 M c n p.1.1| |combinatoricsGraphDef_578 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem abs_le_lem_1956 (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) :
    |combinatoricsGraphDef_578 M c n j| ≤ sumDef_322 (combinatoricsGraphDef_216 M c n) := by
  have h1 : combinatoricsGraphDef_578 M c n j * combinatoricsGraphDef_578 M c n j ≤ sumDef_322 (combinatoricsGraphDef_216 M c n) := by
    unfold sumDef_322 combinatoricsGraphDef_216 artinGaloisDef_1484
    exact Finset.single_le_sum (f := fun i => combinatoricsGraphDef_578 M c n i * combinatoricsGraphDef_578 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |combinatoricsGraphDef_578 M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem abs_le_lem_1916 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (B : ℕ) :
    {n : Fin g → ℤ | sumDef_322 (combinatoricsGraphDef_216 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : sumDef_322 (combinatoricsGraphDef_216 M c n) ≤ B := hn
  have hj : ∀ j, |combinatoricsGraphDef_578 M c n j| ≤ B := fun j => (abs_le_lem_1956 c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [combinatoricsGraphDef_578] at h
    rcases le_or_gt 0 (n j) with core_arithmetic_le_lem_1142 | core_arithmetic_le_lem_1142
    · nlinarith [mul_le_mul_of_nonneg_right hM1 core_arithmetic_le_lem_1142]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 core_arithmetic_le_lem_1142.le]

private theorem combinatorics_graph_eq_lem_4090 (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) (x : matrixDef_596 g → ℂ) :
    mvpolyPolyMvpolyDef_412 s M c n * sumDef_284 M 0 (combinatoricsGraphDef_216 M c n) x =
      matrixDef_272 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        matrixDef_738 (matrixDef_182 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := combinatorics_graph_eq_lem_5978 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (combinatoricsGraphDef_216 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [combinatoricsGraphDef_216, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, combinatoricsGraphDef_578 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [mvpolyPolyMvpolyDef_412, sumDef_364, sumDef_284, matrixDef_738, matrixDef_182, sum_eq_lem_2342, pow_zero, one_mul,
    Complex.exp_add, matrixLinearDef_1310, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem has_sum_norm_eq_lem (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) (x : absDef_104 g) :
    HasSum (fun n => mvpolyPolyMvpolyDef_412 s M c n * sumDef_284 M 0 (combinatoricsGraphDef_216 M c n) x.1) ((combinatoricsGraphDef_456 s M c).1 x) ∧
      Summable fun n => ‖mvpolyPolyMvpolyDef_412 s M c n * sumDef_284 M 0 (combinatoricsGraphDef_216 M c n) x.1‖ := by
  have hs := norm_eq_of_matrix_lem_6 s (τ := matrixDef_182 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [combinatorics_graph_eq_lem_4090 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem sum_mem_lem_1204 (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M)
    (m : matrixDef_580 g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, combinatoricsGraphDef_216 M c n = m) ∧
      matrixLinearDef_1414 M 0 m (combinatoricsGraphDef_456 s M c) = ∑ n ∈ S, mvpolyPolyMvpolyDef_412 s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ sumDef_322 (combinatoricsGraphDef_216 M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact abs_le_lem_1916 hM c B
  rw [sum_eq_of_has_sum_norm_lem hM (d := fun _ => 0) (combinatorics_graph_prop_lem_1008 M c) hfin
    (has_sum_norm_eq_lem hM s c) 0 m]
  refine ⟨(abs_le_lem_1916 hM c (sumDef_322 m).toNat).toFinset.filter fun n => combinatoricsGraphDef_216 M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (abs_le_lem_1916 hM c (sumDef_322 m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem combinatorics_graph_eq_lem_3478 (j : Fin g) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    combinatoricsGraphDef_576 (j ::ₘ s) M c n = combinatoricsGraphDef_578 M c n j * combinatoricsGraphDef_576 s M c n := by
  simp [combinatoricsGraphDef_576]

private theorem card_eq_lem_324 (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * matrixDef_272 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = combinatoricsGraphDef_576 s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [matrixDef_272, combinatoricsGraphDef_576]
  | cons j s ih =>
    rw [combinatorics_graph_eq_lem_5710, Multiset.card_cons, pow_succ, combinatorics_graph_eq_lem_3478, Int.cast_mul, ← ih, combinatorics_graph_eq_lem_5978 hM]
    ring

private theorem card_abs_le_lem_62 (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |combinatoricsGraphDef_578 M c n j| ≤ T) : |combinatoricsGraphDef_576 s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [combinatoricsGraphDef_576]
  | cons j s ih =>
    rw [combinatorics_graph_eq_lem_3478, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem card_le_lem_1056 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (m : matrixDef_580 g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, combinatoricsGraphDef_216 M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ combinatoricsGraphDef_578 M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : combinatoricsGraphDef_578 M c n j * combinatoricsGraphDef_578 M c n j = combinatoricsGraphDef_578 M c n' j * combinatoricsGraphDef_578 M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (artinGaloisDef_1484 j)
      simpa [combinatoricsGraphDef_216, artinGaloisDef_1484] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : combinatoricsGraphDef_578 M c n j = combinatoricsGraphDef_578 M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ combinatoricsGraphDef_578 M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ combinatoricsGraphDef_578 M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [combinatoricsGraphDef_578] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem combinatorics_graph_ne_zero_lem_262 (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem combinatorics_graph_eq_lem_220 (hM : 0 < M) (e : ℤ) :
    matrixLinearDef_1310 M ^ e = matrixLinearDef_1310 M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : matrixLinearDef_1310 M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, combinatorics_graph_ne_zero_lem_262 hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem card_prop_lem_82 (hM : 0 < M) (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) :
    CombinatoricsGraphNs478 M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • combinatoricsGraphDef_456 s M c) := by
  classical
  refine ⟨(ConvexMeasureNs942.mono le_top (artin_galois_prop_lem_2308 hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * matrixDef_900 s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := sum_mem_lem_1204 hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(sumDef_364 M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (sumDef_364 M c n) hK
      have h2 := Int.emod_nonneg (sumDef_364 M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then combinatoricsGraphDef_576 s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [mvpolyPolyMvpolyDef_412, ← mul_assoc, card_eq_lem_324 hM, combinatorics_graph_eq_lem_220 hM]
  · have hT : ∀ n ∈ S, |combinatoricsGraphDef_576 s M c n| ≤ (((sumDef_322 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => card_abs_le_lem_62 s c n fun j => (abs_le_lem_1956 c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (sumDef_322 m)])
    have hcard := card_le_lem_1056 hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then combinatoricsGraphDef_576 s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then combinatoricsGraphDef_576 s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |combinatoricsGraphDef_576 s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((sumDef_322 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((sumDef_322 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((sumDef_322 m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem card_eq_lem_342 (g : ℕ) : Fintype.card (matrixDef_580 g) = finrankDef_26 g := by
  unfold finrankDef_26
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def combinatoricsGraphDef_560 : matrixDef_596 g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def IsCardLtPred10 (M : ℕ) (f : Frame g M) (s t : matrixDef_596 g) : combinatoricsGraphDef_64 g :=
  ((M : ℂ) ^ Multiset.card (combinatoricsGraphDef_560 t)) • combinatoricsGraphDef_456 (combinatoricsGraphDef_560 t) M (f s)

private theorem card_eq_lem_488 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) :
    Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • combinatoricsGraphDef_670 g) *
        ((M : ℂ) ^ Multiset.card (combinatoricsGraphDef_560 t)) • combinatoricsGraphDef_456 (combinatoricsGraphDef_560 t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [matrixSumMatrixDef_10, Derivation.leibniz, combinatorics_graph_eq_lem_1608]
  cases t with
  | none =>
    simp [combinatorics_graph_eq_zero_lem_424, combinatoricsGraphDef_560]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [combinatorics_graph_eq_lem_2270, combinatoricsGraphDef_560, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem matrix_det_eq_lem_66 (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * finrankDef_26 g)) • combinatoricsGraphDef_520 M f = combinatoricsGraphDef_670 g ^ polynomialRingsDef_180 g * (Matrix.of (IsCardLtPred10 M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := card_eq_lem_342 g
  have hk : polynomialRingsDef_180 g = finrankDef_26 g + (2 * g + 3) := by
    simp only [polynomialRingsDef_180]
    ring
  have hA : (Matrix.of fun s t : matrixDef_596 g =>
      Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M (f s))) =
      Matrix.of fun s t => (fun t : matrixDef_596 g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • combinatoricsGraphDef_670 g) t *
        Matrix.of (IsCardLtPred10 M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, card_eq_lem_488 hM]
    rfl
  have matrix_eq_zero_lem_168 : Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (fun s => matrixSumMatrixDef_10 M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • combinatoricsGraphDef_670 g) ^ finrankDef_26 g * (Matrix.of (IsCardLtPred10 M f)).det := by
    rw [Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * finrankDef_26 g) * ((2 * Real.pi * I) ^ finrankDef_26 g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ finrankDef_26 g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (combinatoricsGraphDef_64 g) ((M : ℂ) ^ (2 * finrankDef_26 g)) *
      algebraMap ℂ (combinatoricsGraphDef_64 g) ((2 * Real.pi * I) ^ finrankDef_26 g)⁻¹ *
      algebraMap ℂ (combinatoricsGraphDef_64 g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ finrankDef_26 g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [combinatoricsGraphDef_520, cardDef_72, matrix_eq_zero_lem_168, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (combinatoricsGraphDef_670 g ^ (finrankDef_26 g + (2 * g + 3)) * (Matrix.of (IsCardLtPred10 M f)).det) * key

theorem combinatorics_graph_prop_lem_450 (hM : 0 < M) (f : Frame g M) :
    CombinatoricsGraphNs478 M (polynomialRingsDef_180 g) (polynomialRingsDef_590 g) (polynomialRingsDef_444 g) (((M : ℂ) ^ (2 * finrankDef_26 g)) • combinatoricsGraphDef_520 M f) := by
  classical
  rw [matrix_det_eq_lem_66 hM f]
  have hn := card_eq_lem_342 g
  have hE : ∀ s t, CombinatoricsGraphNs478 M 0 (2 ^ g) 2 (IsCardLtPred10 M f s t) := fun s t =>
    (card_prop_lem_82 hM (combinatoricsGraphDef_560 t) (f s)).mono le_rfl (by cases t <;> simp [combinatoricsGraphDef_560])
  have hP : ∀ σ : Equiv.Perm (matrixDef_596 g), CombinatoricsGraphNs478 M 0 ((2 ^ finrankDef_26 g * 2 ^ g) ^ (finrankDef_26 g + 1))
      ((finrankDef_26 g + 1) * (2 + finrankDef_26 g)) (∏ i, Matrix.of (IsCardLtPred10 M f) (σ i) i) := fun σ => by
    have h := card_sum_prod_mem_lem_4 hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (IsCardLtPred10 M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : CombinatoricsGraphNs478 M 0 ((finrankDef_26 g + 1).factorial * (2 ^ finrankDef_26 g * 2 ^ g) ^ (finrankDef_26 g + 1))
      ((finrankDef_26 g + 1) * (2 + finrankDef_26 g)) (Matrix.of (IsCardLtPred10 M f)).det := by
    rw [Matrix.det_apply]
    have h := sum_mem_lem_70 Finset.univ (fun _ => (2 ^ finrankDef_26 g * 2 ^ g) ^ (finrankDef_26 g + 1))
      (fun σ : Equiv.Perm (matrixDef_596 g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (IsCardLtPred10 M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).combinatorics_graph_prop_lem (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((combinatorics_graph_eq_lem_3466 (g := g) hM).pow hM (polynomialRingsDef_180 g)).mul hM hD
  rw [hn, show 1 * polynomialRingsDef_180 g + 0 = polynomialRingsDef_180 g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ finrankDef_26 g * (2 ^ finrankDef_26 g * 1) ^ polynomialRingsDef_180 g *
        ((finrankDef_26 g + 1).factorial * (2 ^ finrankDef_26 g * 2 ^ g) ^ (finrankDef_26 g + 1)) =
        (finrankDef_26 g + 1).factorial * 2 ^ (finrankDef_26 g + finrankDef_26 g * polynomialRingsDef_180 g + (finrankDef_26 g + g) * (finrankDef_26 g + 1)) := by
      ring
    rw [h1, polynomialRingsDef_590]
    gcongr
    nlinarith [Nat.zero_le (finrankDef_26 g * polynomialRingsDef_180 g), Nat.zero_le (g * polynomialRingsDef_180 g), Nat.zero_le (finrankDef_26 g * g),
      Nat.zero_le (finrankDef_26 g * finrankDef_26 g)]
  · rw [polynomialRingsDef_444]
    nlinarith [Nat.zero_le (finrankDef_26 g * polynomialRingsDef_180 g), Nat.zero_le (finrankDef_26 g * finrankDef_26 g)]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
