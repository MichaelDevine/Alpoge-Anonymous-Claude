import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def MatrixLinearNs222 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem MatrixLinearNs222.mono {N N' : ℕ} {y : R⸨X⸩} (h : MatrixLinearNs222 N y) (hN : N ≤ N') :
    MatrixLinearNs222 N' y := fun k hk => h k (hN.trans hk)

private theorem MatrixLinearNs222.witt_subspace_eq_zero_lem_10 {N : ℕ} {y : R⸨X⸩} (h : MatrixLinearNs222 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem coeff_exists_lem_56 (y : R⸨X⸩) : ∃ N, MatrixLinearNs222 N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem matrix_linear_prop_lem_664 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : MatrixLinearNs222 N y) : MatrixLinearNs222 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.witt_subspace_eq_zero_lem_10 m (by omega)).1 _ (by omega)

private theorem matrix_linear_prop_lem_2176 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : MatrixLinearNs222 N (Φ y)) : MatrixLinearNs222 N y := by
  intro k hk
  by_contra coeff_ne_zero_of_val_lem
  have hy0 : y ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.witt_subspace_eq_zero_lem_10 y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem matrix_linear_eq_lem_1396 {g : ℕ} {G : Finset ℕ} (hG : IsCardLePred18 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem matrix_linear_eq_lem_4638 (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem matrix_linear_lt_lem_402 (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (matrix_linear_eq_lem_4638 G) n

private theorem matrix_linear_lt_lem_470 {g : ℕ} {G : Finset ℕ} (hG : IsCardLePred18 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [matrix_linear_eq_lem_1396 hG]; exact a.2)

private theorem matrix_linear_iff_lem_764 {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (matrix_linear_eq_lem_4638 G)).eq_iff.trans Fin.val_inj

private theorem matrix_linear_eq_lem_6632 {g : ℕ} {G : Finset ℕ} (hG : IsCardLePred18 g G) {k : ℕ} (hk : k ∉ G)
    (core_arithmetic_eq_lem_1694 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, matrix_linear_eq_lem_1396 hG ▸ Nat.count_strict_mono hk core_arithmetic_eq_lem_1694⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem card_mem_lem_60 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) : IsCardLePred18 g C.card_le_of_prime_lem_16 :=
  ⟨hC.card, hC.range⟩

private theorem combinatorics_graph_le_lem_320 (C : CoreArithmeticNs2430 R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem coeff_eq_lem_360 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {j : ℕ} (hj : j ∉ C.card_le_of_prime_lem_16) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.mvpoly_poly_submodule_exists_lem_28 j hj j hj]

private theorem matrix_linear_prop_lem_1462 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {j N : ℕ} (hj : j ∉ C.card_le_of_prime_lem_16)
    (h_le_hyp_8252 : j < N) (hN : 2 * g ≤ N) : MatrixLinearNs222 N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.mvpoly_poly_submodule_exists_lem_28 j hj k hk', hjk]

private theorem matrix_linear_eq_zero_of_coeff_lem {C : CoreArithmeticNs2430 R g} (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.card_le_of_prime_lem_16, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.card_le_of_prime_lem_16
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem coeff_prop_of_sum_lem_12 {C : CoreArithmeticNs2430 R g} (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : MatrixLinearNs222 (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.card_le_of_prime_lem_16) a : ℤ)) • C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a) := by
  rw [← sub_eq_zero]
  refine matrix_linear_eq_zero_of_coeff_lem hB hC (sub_mem hx (sum_mem fun a _ =>
    Genus.core_arithmetic_mem_lem_1086 _ _ (combinatorics_graph_le_lem_320 C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases core_arithmetic_eq_lem_1694 : k < 2 * g
  · obtain ⟨b, rfl⟩ := matrix_linear_eq_lem_6632 (card_mem_lem_60 hC) hk core_arithmetic_eq_lem_1694
    rw [Finset.sum_eq_single b, coeff_eq_lem_360 hC (matrix_linear_lt_lem_402 _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.mvpoly_poly_submodule_exists_lem_28 _ (matrix_linear_lt_lem_402 _ _) _ (matrix_linear_lt_lem_402 _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((matrix_linear_iff_lem_764 _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at core_arithmetic_eq_lem_1694
    rw [hxl k core_arithmetic_eq_lem_1694, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [matrix_linear_prop_lem_1462 hC (matrix_linear_lt_lem_402 _ _) (matrix_linear_lt_lem_470 (card_mem_lem_60 hC) a) le_rfl k core_arithmetic_eq_lem_1694, mul_zero]

section CombinatoricsGraphNs704

variable {C : CoreArithmeticNs2430 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def matrixDetCoeffDef (C : CoreArithmeticNs2430 R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem det_coeff_sum_mem_lem : C.mvpolyPolyMatrixDef_90 Φ S = (matrixDetCoeffDef C Φ S).det := rfl

private theorem coeff_prop_of_sum_lem_10 (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : MatrixLinearNs222 (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.card_le_of_prime_lem_16) a : ℤ)) * matrixDetCoeffDef C Φ S a b := by
  conv_lhs => rw [coeff_prop_of_sum_lem_12 hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [Genus.core_arithmetic_eq_lem_21502, HahnSeries.coeff_smul, smul_eq_mul, matrixDetCoeffDef, Matrix.of_apply]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem matrix_linear_eq_zero_of_det_coeff_lem (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hS : IsCardLePred18 g S) (diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDetCoeffDef C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_mem_of_mvpoly_poly_lem.1 hy
  have artin_galois_eq_lem_3756 : MatrixLinearNs222 (2 * g) (Φ x) := fun k hk =>
    h k fun h_step_hyp_19120 => by have := (hS.2 k h_step_hyp_19120).2; omega
  have hxl := matrix_linear_prop_lem_2176 hΦ artin_galois_eq_lem_3756
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.card_le_of_prime_lem_16) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (matrixDetCoeffDef C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← coeff_prop_of_sum_lem_10 hB hC hx hxl b]
    exact h _ (matrix_linear_lt_lem_402 _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (matrixDetCoeffDef C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.card_le_of_prime_lem_16) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [coeff_prop_of_sum_lem_12 hB hC hx hxl]
  simp [hca]

private theorem coeff_exists_of_det_lem (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hS : IsCardLePred18 g S) (diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDetCoeffDef C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, MatrixLinearNs222 (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := coeff_exists_lem_56 z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := matrixDetCoeffDef C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a)), sum_mem fun a _ =>
      Genus.core_arithmetic_mem_lem_1086 _ _ (polynomial_rings_mem_of_mvpoly_poly_lem.2 ⟨_, combinatorics_graph_le_lem_320 C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases core_arithmetic_eq_lem_1694 : k < 2 * g
    · obtain ⟨b, rfl⟩ := matrix_linear_eq_lem_6632 hS hk core_arithmetic_eq_lem_1694
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at core_arithmetic_eq_lem_1694
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [matrix_linear_prop_lem_664 hΦ (matrix_linear_prop_lem_1462 hC (matrix_linear_lt_lem_402 _ _) (matrix_linear_lt_lem_470 (card_mem_lem_60 hC) a) le_rfl) k core_arithmetic_eq_lem_1694,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with h_step_hyp_56164
    have hj : j ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range j h).2; omega
    have h_step_hyp_20038 := matrix_linear_prop_lem_1462 hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => h_step_hyp_20038.witt_subspace_eq_zero_lem_10 m (by push_cast; omega)).2,
        coeff_eq_lem_360 hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : MatrixLinearNs222 (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), matrix_linear_prop_lem_664 hΦ h_step_hyp_20038 k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (Genus.core_arithmetic_mem_lem_1086 _ _
      (polynomial_rings_mem_of_mvpoly_poly_lem.2 ⟨_, combinatorics_graph_le_lem_320 C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem matrix_linear_eq_of_det_lem_36 (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hS : IsCardLePred18 g S) (diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDetCoeffDef C Φ S).det) :
    ∃ C' : CoreArithmeticNs2430 R g, C'.CoreArithmeticModelNs ∧ C'.card_le_of_prime_lem_16 = S ∧ C.MatrixLinearNs62 C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with h_step_hyp_21066
  have hex := coeff_exists_of_det_lem hC hΦ hS diff_det_eq_of_matrix_lem_6
  have witt_subspace_eq_zero_lem_174 : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => matrix_linear_eq_zero_of_det_coeff_lem hB hC hΦ hS diff_det_eq_of_matrix_lem_6 hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases artin_galois_exists_lem_838 : k = l
    · subst artin_galois_exists_lem_838; simp
    · rw [ite_eq_right artin_galois_exists_lem_838, ite_eq_right (by omega)]
  have h_step_hyp_50248 : ∀ y ∈ B, ∀ N, MatrixLinearNs222 N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine witt_subspace_eq_zero_lem_174 _ (sub_mem hy (sum_mem fun k _ => Genus.core_arithmetic_mem_lem_1086 _ _ (hmem k)))
      fun k hk => ?_
    have h_abs_hyp_36 : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, h_abs_hyp_36, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have h_eq_hyp_6194 : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := coeff_exists_lem_56 y
    rw [h_step_hyp_50248 y hy N hN]
    exact sum_mem fun k _ => Genus.core_arithmetic_mem_lem_1086 _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, h_eq_hyp_6194⟩
  · rw [← sub_eq_zero]
    refine witt_subspace_eq_zero_lem_174 _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases core_arithmetic_exists_lem_758 : k = 0
    · subst core_arithmetic_exists_lem_758; simp
    · rw [ite_eq_right core_arithmetic_exists_lem_758, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := coeff_exists_lem_56 (f' i * f' j)
    rw [h_step_hyp_50248 _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem det_prop_lem_8 (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hS : IsCardLePred18 g S) {C' : CoreArithmeticNs2430 R g} (hC' : C'.CoreArithmeticModelNs) (h_step_hyp_30238 : C'.card_le_of_prime_lem_16 = S)
    (hiso : C.MatrixLinearNs62 C' μ Φ) : IsUnit (matrixDetCoeffDef C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    polynomial_rings_mem_of_mvpoly_poly_lem.1 (hiso.2 ▸ combinatorics_graph_le_lem_320 C' _)
  choose x hx h_mem_hyp_2834 using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.card_le_of_prime_lem_16 := fun b => h_step_hyp_30238 ▸ matrix_linear_lt_lem_402 S b
  have hxl : ∀ b, MatrixLinearNs222 (2 * g) (x b) := fun b => matrix_linear_prop_lem_2176 hΦ
    (h_mem_hyp_2834 b ▸ matrix_linear_prop_lem_1462 hC' (hnot b) (matrix_linear_lt_lem_470 hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.card_le_of_prime_lem_16) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← coeff_prop_of_sum_lem_10 hB hC (hx b) (hxl b) b', h_mem_hyp_2834 b, hC'.mvpoly_poly_submodule_exists_lem_28 _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases h_ne_zero_hyp_1932 : b = b'
  · subst h_ne_zero_hyp_1932
    simp
  · have coeff_ne_zero_of_val_lem : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => h_ne_zero_hyp_1932 ((matrix_linear_iff_lem_764 S).1 h).symm
    simp [h_ne_zero_hyp_1932, coeff_ne_zero_of_val_lem]

end CombinatoricsGraphNs704

theorem matrix_linear_eq_lem_2220 : IsMatrixLinearEqPred368 := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [det_coeff_sum_mem_lem]
  exact ⟨matrix_linear_eq_of_det_lem_36 hB hC hΦ hS, fun ⟨C', hC', h_step_hyp_30238, hiso⟩ =>
    det_prop_lem_8 hB hC hΦ hS hC' h_step_hyp_30238 hiso⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
