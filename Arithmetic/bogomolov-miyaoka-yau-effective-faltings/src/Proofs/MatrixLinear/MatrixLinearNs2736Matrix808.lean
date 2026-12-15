import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.MatrixLinearNs2736
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def matrixDef_808 (C : CoreArithmeticNs2430 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : CoreArithmeticNs2430 R g :=
  ⟨C.card_le_of_prime_lem_16, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : CoreArithmeticNs2430 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem witt_subspace_eq_lem_1334 (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem coeff_eq_lem_120 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((matrixDef_808 C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [matrixDef_808, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, witt_subspace_eq_lem_1334]

theorem matrix_linear_prop_of_coeff_lem_2 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.CoreArithmeticNs2712 μ (matrixDef_808 C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [CoreArithmeticNs2430.c, coeff_eq_lem_120 hcoeff, add_sub_cancel]

private theorem supp_coeff_eq_lem_22 (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem matrix_linear_prop_of_coeff_lem_10 (hC : C.CoreArithmeticModelNs) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (matrixDef_808 C μ Φ).CoreArithmeticModelNs := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (matrixDef_808 C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (matrixDef_808 C μ Φ).f l := by
        simp only [matrixDef_808, smul_smul, witt_subspace_eq_lem_1334, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [core_arithmetic_eq_lem_21502]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [matrixDef_808, hC.one]
  · simp [matrixDef_808, hC.zero j hj]
  · rw [coeff_eq_lem_120 hcoeff, hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (matrixDef_808 C μ Φ).f i * (matrixDef_808 C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [matrixDef_808, map_mul, polynomial_rings_eq_lem_646]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem matrix_linear_eq_lem_13170 : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (matrixDef_808 C μ Φ).ring := by
  rw [CoreArithmeticNs2430.ring, AlgHom.map_adjoin, CoreArithmeticNs2430.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (matrixDef_808 C μ Φ).f l := by
      simp only [matrixDef_808, smul_smul, witt_subspace_eq_lem_1334, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact core_arithmetic_mem_lem_1086 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact core_arithmetic_mem_lem_1086 _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem matrix_linear_prop_of_coeff_lem_14 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.PolynomialRingsNs34) :
    (matrixDef_808 C μ Φ).PolynomialRingsNs34 := by
  intro j w hw
  rw [(matrix_linear_prop_of_coeff_lem_2 hcoeff).2, h j w hw, mul_zero]

theorem matrix_linear_eq_of_coeff_lem_20 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem matrix_linear_prop_of_coeff_lem_4 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.PolynomialRingsNs74) :
    (matrixDef_808 C μ Φ).PolynomialRingsNs74 := by
  refine ⟨?_, fun k hk h_lt_hyp_224 => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, matrix_linear_eq_of_coeff_lem_20 hcoeff, smul_smul, witt_subspace_eq_lem_1334]
    simp
  · change ((matrixDef_808 C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [coeff_eq_lem_120 hcoeff, h.2 k hk h_lt_hyp_224, mul_zero]

theorem deriv_eq_of_coeff_lem_4 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem matrix_linear_eq_of_coeff_lem_4 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (matrixDef_808 C μ Φ).derivDef_2 i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.derivDef_2 i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((matrixDef_808 C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, coeff_eq_lem_120 hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [witt_subspace_eq_lem_1334, witt_subspace_eq_lem_1334]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold CoreArithmeticNs2430.derivDef_2
  rw [finsum_congr key, ← mul_finsum' _ _ (supp_coeff_eq_lem_22 Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, witt_subspace_eq_lem_1334, ← sub_eq_add_neg]
  ring

theorem deriv_eq_of_coeff_lem_2 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (matrixDef_808 C μ Φ).f h' * LaurentSeries.derivative R ((matrixDef_808 C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [matrix_linear_eq_of_coeff_lem_20 hcoeff, smul_smul, witt_subspace_eq_lem_1334, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [matrixDef_808, map_smul, deriv_eq_of_coeff_lem_4 hcoeff, map_mul]
  simp only [polynomial_rings_eq_lem_646, map_mul]
  ring

theorem matrix_linear_eq_of_coeff_lem_8 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (matrixDef_808 C μ Φ).matrix_linear_eq_lem_128 = C.matrix_linear_eq_lem_128 := by
  unfold CoreArithmeticNs2430.matrix_linear_eq_lem_128
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_le_of_prime_lem_16} => C.derivDef_2 C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_le_of_prime_lem_16} => (matrixDef_808 C μ Φ).derivDef_2
      (matrixDef_808 C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (matrixDef_808 C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((matrixDef_808 C μ Φ).f ((matrixDef_808 C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (matrixDef_808 C μ Φ).top = C.top from rfl]
    rw [deriv_eq_of_coeff_lem_2 hcoeff, matrix_linear_eq_of_coeff_lem_4 hcoeff, ← mul_assoc, witt_subspace_eq_lem_1334, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_le_of_prime_lem_16} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [witt_subspace_eq_lem_1334, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem witt_exists_of_prime_lem (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : CoreArithmeticNs2430 R g, C'.CoreArithmeticModelNs ∧ C.CoreArithmeticNs2712 μ C' ∧ C.MatrixLinearNs62 C' μ Φ ∧ C'.matrix_linear_eq_lem_128 = C.matrix_linear_eq_lem_128 ∧ (C.PolynomialRingsNs74 → C'.PolynomialRingsNs74) ∧
      (C.PolynomialRingsNs34 → C'.PolynomialRingsNs34) :=
  ⟨matrixDef_808 C μ Φ, matrix_linear_prop_of_coeff_lem_10 hC hcoeff, matrix_linear_prop_of_coeff_lem_2 hcoeff, ⟨hΦ, matrix_linear_eq_lem_13170⟩, matrix_linear_eq_of_coeff_lem_8 hcoeff,
    matrix_linear_prop_of_coeff_lem_4 hcoeff, matrix_linear_prop_of_coeff_lem_14 hcoeff⟩

end Arithmetic2.MilnorWood.Genus.MatrixLinearNs2736
