import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442Part2

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville CoreArithmeticNs3666

namespace ConvexMeasureNs868

private theorem integral_eq_lem_266 {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrable_eq_lem_184 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem sum_le_lem_92 {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrable_eq_lem_184 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrable_eq_lem_184 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_eq_lem_266 (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem convex_measure_prop_lem_1196 (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have h_eq_hyp_5382 : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    h_eq_hyp_5382, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem sum_mem_lem_1364 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (polynomial_rings_eq_lem_496 : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have convexMeasureDef_116 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := sum_le_lem_92 ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, polynomial_rings_eq_lem_496])
    rw [convex_measure_prop_lem_1196 a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero convexMeasureDef_116
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem sum_mem_of_mono_lem_4 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem abs_le_lem_882 (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : ConvexMeasureReductionNs}

private theorem mono_le_lem_62 (y : A.M.F) (s : ℝ) : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (y.step s) ∧
    ConvexMeasureNs826.matrixLinearDef_900 (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top).trans_eq ?_⟩
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass_2]
  simp

private theorem sum_mem_of_mono_lem_10 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j)) :=
  fun _ _ h => ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (y.anti (by gcongr))

private theorem sum_mem_lem_170 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j))) (ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.integral_eq_lem_234
  have norm := hy.finrank_abs_zmod_eq_lem
  rw [A.mass_2] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass_2),
      sum_mem_of_mono_lem_4 (sum_mem_of_mono_lem_10 y R),
    coeff, ← mean, norm]
  ring

end ConvexMeasureNs868

open ConvexMeasureNs868 in
theorem convex_measure_eq_lem_6968 : ConvexMeasureNs868 := by
  intro A y z R' R hy hz
  have my := hy.integral_eq_lem_234
  have witt_subspace_eq_lem_2366 := hz.integral_eq_lem_234
  rw [A.mass_2, mul_one] at my witt_subspace_eq_lem_2366
  have polynomial_rings_iff_lem_290 := sum_mem_lem_1364 (fun j => ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R' : ℝ) - j)))
      (fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (mono_le_lem_62 y _).1) (fun j => (mono_le_lem_62 y _).2)
        (fun i => (mono_le_lem_62 z _).1)
    (fun i => (mono_le_lem_62 z _).2) (convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 z.matrix_linear_eq_lem_3254) (sum_mem_lem_170 hy)
        (sum_mem_lem_170 hz)
  simp only [abs_le_lem_882, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← witt_subspace_eq_lem_2366] at polynomial_rings_iff_lem_290
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [polynomial_rings_iff_lem_290]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville NumberField

private abbrev matrixDef_14 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem witt_subspace_eq_of_matrix_lem_130 {R : Type} [CommRing R] (a b : R) : matrixDef_14 (a * b) =
    matrixDef_14 a * matrixDef_14 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrix_prime_le_lem {R : Type} [CommRing R] (a b : R) : matrixDef_14 (a + b) =
    matrixDef_14 a + matrixDef_14 b := by
  ext i j
  simp

private theorem core_arithmetic_le_of_matrix_prime_lem_2 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.CoreArithmeticNs16)
    {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem matrix_le_lem_104 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (c : A.CoreArithmeticNs16) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixDef_14 c) (A.B.IsPolynomialRingsExistsPred102 ℓ U) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U := by
  refine (A.B.matrix_fld_12 ℓ _ U).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ?_)
  have e : matrixLinearDef_18 (matrixDef_14 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ U).trans (CoreArithmeticNs170.Sub.matrix_eq_lem U).le

private theorem prime_le_lem_60 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) : A.B.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub Unit) =
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [A.B.prop_fld_2220]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748

private theorem matrix_le_lem_110 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.IsPolynomialRingsExistsPred102 ℓ U ≤
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [← prime_le_lem_60 A ℓ]
  exact (A.B.IsPolynomialRingsExistsPred102 ℓ).mono le_top

private theorem matrix_le_lem_190 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (c : A.CoreArithmeticNs16) :
    A.B.op ℓ (matrixDef_14 c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [← prime_le_lem_60 A ℓ]
  exact matrix_le_lem_104 A ℓ c ⊤

private theorem witt_subspace_eq_of_prime_lem_52 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixDef_14 (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) = A.B.IsPolynomialRingsExistsPred102 ℓ U := by
  have e : matrixDef_14 (m : A.CoreArithmeticNs16) = matrixMatrixDef_262 A.CoreArithmeticNs16 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.IsPolynomialRingsExistsPred102 ℓ U ∈ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.C Unit := (A.B.prop_fld_224 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have core_arithmetic_eq_lem_15176 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrix_eq_fld_2, A.B.coeffAbsSumDef ℓ _ hC _ hm0, core_arithmetic_eq_lem_15176, Nat.cast_zero]
  exact Closed2.convex_measure_mem_lem_46 hC

private theorem witt_subspace_le_of_prime_lem_28 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (c : A.CoreArithmeticNs16) {S : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit}
    (h : S ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o) : A.B.op ℓ (matrixDef_14 c) S ≤ A.B.op ℓ (matrixDef_14 c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o :=
  core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ h

private theorem witt_subspace_le_of_prime_lem_48 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (α β : A.CoreArithmeticNs16) (hαβ : IsWittSubspaceExistsPred232 ℓ α β)
    (Y Z : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit) (hY : A.B.op ℓ (matrixDef_14 α) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Y)
    (IsConvexMeasureExistsPred82 : A.B.op ℓ (matrixDef_14 β) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.IsPolynomialRingsExistsPred102 ℓ U ≤ (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Y) ⊔ (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.CoreArithmeticNs16) (W : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit), A.B.op ℓ (matrixDef_14 c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ W →
      A.B.op ℓ (matrixDef_14 (d * c)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (matrix_le_lem_104 A ℓ _ U) ?_
    rw [mul_comm, witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
    exact (witt_subspace_le_of_prime_lem_28 A ℓ c ((matrix_le_lem_104 A ℓ d U).trans (matrix_le_lem_110 A ℓ U))).trans hW
  calc A.B.IsPolynomialRingsExistsPred102 ℓ U = A.B.op ℓ (matrixDef_14 (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) := (witt_subspace_eq_of_prime_lem_52 A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixDef_14 (x * α) + matrixDef_14 (y * β)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) := by rw [← matrix_prime_le_lem, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z IsConvexMeasureExistsPred82))

private theorem witt_subspace_eq_of_prime_lem_92 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (α β : A.CoreArithmeticNs16) (hαβ : IsWittSubspaceExistsPred232 ℓ α β)
    (Y Z : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit) (hY : A.B.op ℓ (matrixDef_14 α) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Y)
    (IsConvexMeasureExistsPred82 : A.B.op ℓ (matrixDef_14 β) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) Y + (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) Z =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y ⊓ Z) := by
  have matrix_linear_exists_of_matrix_lem_30 := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.core_arithmetic_eq_lem_17832 (A := A.B.IsPolynomialRingsExistsPred102 ℓ U) (B := A.B.IsPolynomialRingsExistsPred102 ℓ U)
      (a := A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Y)
    (b := A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, sup_idem, inf_idem,
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 (witt_subspace_le_of_prime_lem_48 A ℓ α β hαβ Y Z hY IsConvexMeasureExistsPred82 U), zero_add] at matrix_linear_exists_of_matrix_lem_30
  rw [matrix_linear_exists_of_matrix_lem_30, ← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318 (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem witt_subspace_prop_of_prime_lem_24 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : IsWittSubspaceExistsPred232 ℓ a b)
    (hc : IsWittSubspaceExistsPred232 ℓ a c) : IsWittSubspaceExistsPred232 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem witt_subspace_eq_of_prime_lem_114 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : IsWittSubspaceExistsPred232 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem sum_prod_le_lem : IsMatrixPrimeSumLePred := by
  intro A ℓ k a Y X U matrix_linear_eq_lem_10524 hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y v) =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixDef_14 (∏ v ∈ s, a v)) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_top], le_top⟩
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      have hcop : IsWittSubspaceExistsPred232 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => witt_subspace_prop_of_prime_lem_24 ℓ) (witt_subspace_eq_of_prime_lem_114 ℓ _)
          fun w hw => matrix_linear_eq_lem_10524 (fun e => core_arithmetic_eq_lem_15176 (e ▸ hw))
      rw [Finset.sum_insert core_arithmetic_eq_lem_15176, Finset.inf_insert, Finset.prod_insert core_arithmetic_eq_lem_15176, ih.1]
      refine ⟨witt_subspace_eq_of_prime_lem_92 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
        exact (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (matrix_le_lem_190 A ℓ _)).trans (hY v).1
      · rw [mul_comm, witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
        exact (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (matrix_le_lem_190 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_3936 _ (Finset.le_inf fun v _ => (hY v).2)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville

namespace CoreArithmeticNs2130

def IsMatrixLtPred36 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem core_arithmetic_eq_of_matrix_lem_266 {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * ConvexMeasureNs2026.matrixDef_328 α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, ConvexMeasureNs2026.matrixDef_328, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end CoreArithmeticNs2130

open CoreArithmeticNs2130 in
theorem matrix_abs_ne_lem : CoreArithmeticNs2130 := by
  intro R _ s Q e
  refine ⟨IsMatrixLtPred36 s Q e, ?_, ?_⟩
  · ext i k
    rw [core_arithmetic_eq_of_matrix_lem_266]
    simp only [IsMatrixLtPred36, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have coeff_ne_zero_of_val_lem : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right coeff_ne_zero_of_val_lem, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have coeff_ne_zero_of_val_lem : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right coeff_ne_zero_of_val_lem]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [IsMatrixLtPred36, ite_eq_left h]⟩
    · exact Or.inl (by simp only [IsMatrixLtPred36, ite_eq_right h])

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end
