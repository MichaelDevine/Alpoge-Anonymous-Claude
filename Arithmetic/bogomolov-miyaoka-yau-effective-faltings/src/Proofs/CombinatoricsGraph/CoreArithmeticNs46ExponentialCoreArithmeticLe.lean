import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46

open PolynomialRingsNs50
open HahnSeries (single)

section Exponential

private theorem core_arithmetic_le_lem_5350 (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem core_arithmetic_le_lem_1964 (y : ℕ) : 8 * y ≤ ex y := by
  have := core_arithmetic_le_lem_5350 y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem mono_le_lem_60 : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem polynomial_rings_le_lem_680 (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := core_arithmetic_le_lem_1964 (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section CoreArithmeticNs524

private def MatrixLinearNs222 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem MatrixLinearNs222.witt_subspace_eq_zero_lem_10 {N : ℕ} {y : R⸨X⸩} (h : MatrixLinearNs222 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem matrix_linear_prop_lem_664 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : MatrixLinearNs222 N y) : MatrixLinearNs222 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.witt_subspace_eq_zero_lem_10 m (by omega)).1 _ (by omega)

private theorem matrix_linear_eq_lem_1396 {G : Finset ℕ} (hG : IsCardLePred18 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem matrix_linear_lt_lem_402 (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem matrix_linear_lt_lem_470 {G : Finset ℕ} (hG : IsCardLePred18 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [matrix_linear_eq_lem_1396 hG]; exact a.2)

private theorem matrix_linear_iff_lem_764 (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem matrix_linear_eq_lem_6632 {G : Finset ℕ} (hG : IsCardLePred18 g G) {k : ℕ} (hk : k ∉ G)
    (core_arithmetic_eq_lem_1694 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, matrix_linear_eq_lem_1396 hG ▸ Nat.count_strict_mono hk core_arithmetic_eq_lem_1694⟩, Nat.nth_count hk⟩

private theorem card_mem_lem_60 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) : IsCardLePred18 g C.card_le_of_prime_lem_16 :=
  ⟨hC.card, hC.range⟩

private theorem combinatorics_graph_le_lem_320 (C : CoreArithmeticNs2430 R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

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

private theorem coeff_eq_lem_404 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (l : ℕ) {k : ℕ} (hk : k ∉ C.card_le_of_prime_lem_16) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.mvpoly_poly_submodule_exists_lem_28 l hl k hk

end CoreArithmeticNs524

section WittSubspaceNs1140

private theorem coeff_eq_zero_of_mvpoly_poly_lem_68 {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : mvpolyPolyAbsDef_78.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end WittSubspaceNs1140

section Identities

variable {C C' : CoreArithmeticNs2430 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def matrixDetCoeffDef (C : CoreArithmeticNs2430 R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem sum_mem_lem_188 {μ : Rˣ} (hiso : C.MatrixLinearNs62 C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, combinatorics_graph_le_lem_320 C l, rfl⟩

private theorem combinatorics_graph_prop_of_sum_lem_62 (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) (hiso : C.MatrixLinearNs62 C' 1 Φ)
    {t : R} (ht : C.mvpolyPolyMatrixDef_90 Φ C'.card_le_of_prime_lem_16 * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.card_le_of_prime_lem_16) b) = ∑ a : Fin g,
      (t * (matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a)) := by
  rw [← sub_eq_zero]
  refine matrix_linear_eq_zero_of_coeff_lem hB hC' (sub_mem (combinatorics_graph_le_lem_320 C' _) (sum_mem fun a _ =>
    Genus.core_arithmetic_mem_lem_1086 _ _ (sum_mem_lem_188 hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases core_arithmetic_eq_lem_1694 : k < 2 * g
  · obtain ⟨b', rfl⟩ := matrix_linear_eq_lem_6632 (card_mem_lem_60 hC') hk core_arithmetic_eq_lem_1694
    have hM : ∑ a : Fin g, t * (matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))).coeff (-(Nat.nth (· ∉ C'.card_le_of_prime_lem_16) b' : ℤ)) =
        t * ((matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16).adjugate * matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [matrixDetCoeffDef, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16).det = C.mvpolyPolyMatrixDef_90 Φ C'.card_le_of_prime_lem_16 from rfl, ht, one_mul,
      coeff_eq_lem_404 hC' _ (matrix_linear_lt_lem_402 _ _), sub_eq_zero]
    exact if_congr ((matrix_linear_iff_lem_764 _).trans eq_comm) rfl rfl
  · rw [not_lt] at core_arithmetic_eq_lem_1694
    rw [matrix_linear_prop_lem_1462 hC' (matrix_linear_lt_lem_402 _ _) (matrix_linear_lt_lem_470 (card_mem_lem_60 hC') b) le_rfl k core_arithmetic_eq_lem_1694,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [matrix_linear_prop_lem_664 hiso.1 (matrix_linear_prop_lem_1462 hC (matrix_linear_lt_lem_402 _ _)
      (matrix_linear_lt_lem_470 (card_mem_lem_60 hC) a) le_rfl) k core_arithmetic_eq_lem_1694, mul_zero]

private theorem coeff_sum_mem_lem_46 (hB : MatrixLinearNs1716) (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) (hiso : C.MatrixLinearNs62 C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have h_step_hyp_21996 : j ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range j h).2; omega
  have h_lt_hyp_1822 : j ∉ C'.card_le_of_prime_lem_16 := fun h => by have := (hC'.range j h).2; omega
  have h_step_hyp_20038 := matrix_linear_prop_lem_1462 hC h_step_hyp_21996 (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => h_step_hyp_20038.witt_subspace_eq_zero_lem_10 m (by push_cast; omega)).2,
      coeff_eq_lem_404 hC j h_step_hyp_21996]
    simp
  rw [← sub_eq_zero]
  refine matrix_linear_eq_zero_of_coeff_lem hB hC' (sub_mem (combinatorics_graph_le_lem_320 C' _) (sub_mem (sum_mem_lem_188 hiso _)
    (sum_mem fun l _ => Genus.core_arithmetic_mem_lem_1086 _ _ (combinatorics_graph_le_lem_320 C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, coeff_eq_lem_404 hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, matrix_linear_prop_lem_664 hiso.1 h_step_hyp_20038 k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : CoreArithmeticNs2430 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem coeff_le_lem_160 (ν : RingSeminorm R) (s : ℕ) : AbelianHeightsNs314 ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem matrix_linear_le_lem_138 {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem combinatorics_graph_prop_lem_84 (hB : MatrixLinearNs1716) (hL : IsLogExpLePred10) (h_le_hyp_8874 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) (hiso : C.MatrixLinearNs62 C' 1 Φ) (ht : C.mvpolyPolyMatrixDef_90 Φ C'.card_le_of_prime_lem_16 * t = 1)
    (h_le_hyp_1062 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν s (Φ (C.f j))) (b : Fin g) :
    AbelianHeightsNs314 ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.card_le_of_prime_lem_16) b)) := by
  obtain ⟨-, hy, hsum, -, diff_det_eq_of_matrix_lem_6⟩ := hL R ν h_le_hyp_8874
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := core_arithmetic_le_lem_1964 s; omega
  have det_eq_lem_132 : ex s ≤ ex (ex s) := by have := core_arithmetic_le_lem_1964 (ex s); omega
  have h_step_hyp_674 : ∀ a : Fin g, AbelianHeightsNs314 ν s (Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))) := fun a =>
    hΦ _ (by have := matrix_linear_lt_lem_470 (card_mem_lem_60 hC) a; omega)
  have hM : ∀ a b', ν (matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16 a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (h_step_hyp_674 a)).2.2.2.2.2 _ (by omega)
  have hadj := (diff_det_eq_of_matrix_lem_6 (Fin g) (matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16) (ex s) (by simp; omega) hM).2
  have h_step_hyp_40776 : ∀ a, ν (t * (matrixDetCoeffDef C Φ C'.card_le_of_prime_lem_16).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul h_le_hyp_1062 (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [combinatorics_graph_prop_of_sum_lem_62 hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact matrix_linear_le_lem_138 (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (h_step_hyp_674 a)).1 σ (by omega))).2.2.2.1 _ (h_step_hyp_40776 a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := core_arithmetic_le_lem_1964 (ex (ex s))
  omega

private theorem combinatorics_graph_le_lem_2946 (hB : MatrixLinearNs1716) (hL : IsLogExpLePred10) (h_le_hyp_8874 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) (hiso : C.MatrixLinearNs62 C' 1 Φ) (ht : C.mvpolyPolyMatrixDef_90 Φ C'.card_le_of_prime_lem_16 * t = 1)
    (h_le_hyp_1062 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν h_le_hyp_8874
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases h_mem_hyp_3684 : j ∈ C'.card_le_of_prime_lem_16
  · rw [hC'.zero j h_mem_hyp_3684]
    exact coeff_le_lem_160 ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := matrix_linear_eq_lem_6632 (card_mem_lem_60 hC') h_mem_hyp_3684 hj2
    exact (hy _ _ (combinatorics_graph_prop_lem_84 hB hL h_le_hyp_8874 hs hC hC' hiso ht h_le_hyp_1062 hΦ b)).1 _
      (polynomial_rings_le_lem_680 s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have h_step_hyp_36098 : s ≤ σ := polynomial_rings_le_lem_680 s (m := 0) (by omega)
  have h_le_hyp_8982 : ex s ≤ σ := polynomial_rings_le_lem_680 s (m := 1) (by omega)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ l ∈ Finset.range j, AbelianHeightsNs314 ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (polynomial_rings_le_lem_680 s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two h_le_hyp_8982))
  have h_step_hyp_51396 := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact matrix_linear_le_lem_138 (by omega)) polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_eq_hyp_6100 : AbelianHeightsNs314 ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact matrix_linear_le_lem_138 (by omega)) fun i _ => by
      fin_cases i
      · simpa using h_eq_hyp_6100
      · simpa using (hy _ _ h_step_hyp_51396).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [coeff_sum_mem_lem_46 hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := core_arithmetic_le_lem_1964 σ
  omega

private theorem combinatorics_graph_le_lem_2200 (hL : IsLogExpLePred10) (h_le_hyp_8874 : ν 1 ≤ 1) (hC' : C'.CoreArithmeticModelNs) {L : ℕ} (h_step_hyp_54720 : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν L (C'.f j)) : ν C'.matrix_linear_eq_lem_128 ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨h_prod_hyp_2, hy, -, -, diff_det_eq_of_matrix_lem_6⟩ := hL R ν h_le_hyp_8874
  set E := ex (4 * L + 3) with hE
  have h_finrank_le_hyp_46 : L ≤ ex L := by have := core_arithmetic_le_lem_1964 L; omega
  have hLE : ex L ≤ E := mono_le_lem_60 (by omega)
  unfold CoreArithmeticNs2430.matrix_linear_eq_lem_128
  refine (diff_det_eq_of_matrix_lem_6 _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have h_le_hyp_3382 : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with h_step_hyp_12596
  have h_mem_hyp_1420 : AbelianHeightsNs314 ν (4 * L + 3) y := by
    have h1 := h_prod_hyp_2 L (2 * g + 1) 1 (by omega) (h_le_hyp_8874.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have h_mem_hyp_1406 : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (matrix_linear_prop_lem_1462 hC' h'.2 h'.1.2 le_rfl).witt_subspace_eq_zero_lem_10 n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases h_le_hyp_5492 : m ∈ C'.card_le_of_prime_lem_16
      · intro n _
        rw [hC'.zero m h_le_hyp_5492, HahnSeries.coeff_zero]
      · exact fun n hn => (matrix_linear_prop_lem_1462 hC' h_le_hyp_5492 h_le_hyp_3382 (by omega)).witt_subspace_eq_zero_lem_10 n (by push_cast; omega)
    exact coeff_eq_zero_of_mvpoly_poly_lem_68 (coeff_eq_zero_of_mvpoly_poly_lem_68 hA hB) (deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hD) _ (by omega)
  have h_step_hyp_18170 : C'.derivDef_2 C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold CoreArithmeticNs2430.derivDef_2
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [h_mem_hyp_1406 l (by omega), zero_mul])
  rw [h_step_hyp_18170]
  have h_mem_hyp_4048 : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ h_mem_hyp_1420).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have h_le_hyp_1368 : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast matrix_linear_le_lem_138 (by omega)
  push_cast at h_le_hyp_1368
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (h_mem_hyp_4048 _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (h_mem_hyp_4048 _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_1368 (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem combinatorics_graph_eq_lem_1710 : IsCoreArithmeticEqPred904 := by
  intro hS hL R _ ν g s t C C' Φ h_le_hyp_8874 hs hC hC' hiso ht h_le_hyp_1062 hΦ
  have hf := combinatorics_graph_le_lem_2946 hS.val_fld_5560 hL h_le_hyp_8874 hs hC hC' hiso ht h_le_hyp_1062 hΦ
  have hmono := (hL R ν h_le_hyp_8874).2.1
  have h_le_hyp_8228 : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (polynomial_rings_le_lem_680 s (by omega))
  refine ⟨fun j hj => (hmono _ _ (h_le_hyp_8228 j hj)).1 _ (polynomial_rings_le_lem_680 s (by omega)), ?_⟩
  refine (combinatorics_graph_le_lem_2200 hL h_le_hyp_8874 hC' ((polynomial_rings_le_lem_680 s (m := 0) (by omega)).trans' hs) h_le_hyp_8228).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with h_log_abs_hyp_20
  have h1 : 4 * L + 3 ≤ ex L := by
    have := core_arithmetic_le_lem_5350 L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := core_arithmetic_le_lem_1964 (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    mono_le_lem_60 ((Nat.mul_le_mul_left 3 (mono_le_lem_60 h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, h_log_abs_hyp_20]; rfl
    _ ≤ ex^[9 * (g + 2)] s := polynomial_rings_le_lem_680 s (by omega)

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
