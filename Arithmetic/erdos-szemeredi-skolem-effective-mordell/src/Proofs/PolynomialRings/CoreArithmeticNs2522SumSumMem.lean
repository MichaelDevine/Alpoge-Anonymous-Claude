import Proofs.PolynomialRings.CoreArithmeticNs2522AbsExistsPred338
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumEqCard
import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

variable {g M : ℕ}

private theorem has_sum_sum_mem_lem_16 {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D → Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) : HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v core_arithmetic_eq_lem_15176) f]
  refine hasSum_sum_of_ne_finset_zero fun v core_arithmetic_eq_lem_15176 => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem polynomial_rings_eq_lem_4650 (hM : M ≠ 0) (N : ℤ) :
    ex (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = ex (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [ex, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _), ← sum_prod_mem_lem_78 (N / (M : ℤ) ^ 2), ex, ex,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem deg_abs_le_lem_6 (v : Fin g → ℤ) (i : Fin g) : |v i| ≤ (combinatoricsGraphDef_18 v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (combinatoricsGraphDef_18 v).degree := Finsupp.le_degree s(i, i) (combinatoricsGraphDef_18 v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem abs_eq_lem_654 (hM : M ≠ 0) (b : CoreArithmeticNs3768 g M) : PolynomialRingsNs2194 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
    (polynomialRingsDef_376 M (ex (2 / M ^ 2)) b) fun ξ => matrixDef_668 M (matrixSumDef M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun x => ex (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * sumDef_510 (combinatoricsGraphDef_18 x) ξ else 0
  have core_arithmetic_eq_lem_15176 : ∀ l i, (M : ℂ) * IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l i = v l i := fun l i => by
    simp only [IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have h_abs_hyp_36 : ∀ l, coreArithmeticDef_2526 b * term (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 b) l = F (v l) := fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [polynomial_rings_eq_lem_4650 hM, term, sum_eq_lem_772 (core_arithmetic_eq_lem_15176 l), matrix_linear_eq_lem_4958, mul_left_comm, mul_comm, coreArithmeticDef_2526,
      ← matrix_linear_eq_lem_4958]
    congr 2
    simp only [dotProduct, artinGaloisDef_132, IsConvexMeasureExistsPred2, v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (matrixDef_668 M (matrixSumDef M ξ) b) := by
    have h := (norm_eq_lem_54 hξ.2 (IsConvexMeasureExistsPred2 b) none).of_norm.hasSum.mul_left (coreArithmeticDef_2526 b)
    rw [core_arithmetic_eq_lem_9660 hξ.1, ← matrix_linear_eq_lem_10374 hξ.1]
    simpa only [Option.elim_none, one_mul, exp_norm_sum_eq_lem, Function.comp_def, ← h_abs_hyp_36] using h
  have h2 : HasSum F (matrixDef_668 M (matrixSumDef M ξ) b) := (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have matrix_linear_eq_lem_5150 : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ}, (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      combinatoricsGraphDef_18 x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := has_sum_sum_mem_lem_16 h2 combinatoricsGraphDef_18 (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => matrix_linear_eq_lem_5150 (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (deg_abs_le_lem_6 x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, polynomialRingsDef_376, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, matrix_linear_eq_lem_5150 he]

end CoreArithmeticNs2522
