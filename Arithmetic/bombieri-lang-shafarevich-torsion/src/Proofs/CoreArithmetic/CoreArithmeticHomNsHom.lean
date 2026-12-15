module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs318PairCoreArithmeticEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticHomNs
open PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
open Finset hiding antidiagonal mem_antidiagonal
open Finset.HasAntidiagonal
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {σ : Type} [Fintype σ] [DecidableEq σ]

section Hom
variable {E : Type} [Ring E] [Algebra K E]

def hom (τ : σ → K) (c : MvPowerSeries σ E) (k : ℕ) : E :=
  ∑ I ∈ finsuppAntidiag univ k, (∏ j, τ j ^ I j) • MvPowerSeries.coeff I c

theorem deg_sum_iff_lem {I : σ →₀ ℕ} {k : ℕ} : I ∈ finsuppAntidiag univ k ↔ I.degree = k := by
  simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem sum_mem_lem_286 (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp only [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, smul_mul_smul_comm, ← sum_product',
    sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, deg_sum_iff_lem, mem_antidiagonal, mem_product, and_self, and_true] at h ⊢
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, deg_sum_iff_lem, mem_antidiagonal, mem_product, and_true] at h ⊢
    rw [map_add, h.2.1, h.2.2, h.1]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    rw [← h.2]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, deg_sum_iff_lem, mem_product] at h
    rw [← h.2.1, ← h.2.2]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2, Finsupp.add_apply, pow_add, prod_mul_distrib]

theorem coeff_eq_zero_lem_218 (τ : σ → K) (k : ℕ) : hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hom, hk]
  · refine sum_eq_zero fun I hI => ?_
    rw [MvPowerSeries.coeff_one, ite_eq_right, smul_zero]
    rintro rfl
    exact hk (deg_sum_iff_lem.1 hI).symm

def coeffDef_38 (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem coeff_eq_lem_164 (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (coeffDef_38 j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem deg_eq_lem_116 (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) : hom τ (coeffDef_38 j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (deg_sum_iff_lem.2 (Finsupp.degree_single _ _)) fun I hI coeff_ne_zero_of_val_lem => ?_]
  · rw [coeff_eq_lem_164, Finsupp.single_eq_same, ite_eq_left rfl, prod_eq_single_of_mem j (mem_univ j) fun i _ hi => ?_,
      Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · rw [coeff_eq_lem_164, ite_eq_right, smul_zero]
    intro h
    have hk := deg_sum_iff_lem.1 hI
    rw [h, Finsupp.degree_single] at hk
    exact coeff_ne_zero_of_val_lem (hk ▸ h)
end Hom

variable (G : CoreArithmeticNs506 M) (A : Subalgebra K M.toCoreArithmeticNs170.matrixLinearDef_1282)

structure CoreArithmeticHomNs2 (f : (σ → K) → M.toCoreArithmeticNs170.matrixLinearDef_1282) (c : MvPowerSeries σ M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop where
  zero : MvPowerSeries.coeff 0 c = 1
  deg : ∀ I a, G.π a * MvPowerSeries.coeff I c = MvPowerSeries.coeff I c * G.π (a + I.degree)
  up : ∀ τ a b, b < a → G.π a * f τ * G.π b = 0
  poly : ∀ τ a (k : ℕ), G.π a * f τ * G.π (a + k) = hom τ c k * G.π (a + k)
  mem : ∀ τ, f τ ∈ A
  coeff_mem : ∀ I, MvPowerSeries.coeff I c ∈ A

namespace CoreArithmeticHomNs2
variable {G A} {f g : (σ → K) → M.toCoreArithmeticNs170.matrixLinearDef_1282} {c d : MvPowerSeries σ M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem core_arithmetic_eq_lem_7824 (h : CoreArithmeticHomNs2 G A f c) (τ : σ → K) (a : ℤ) (k : ℕ) : G.π a * hom τ c k = hom τ c k * G.π (a + k) := by
  rw [hom, mul_sum, sum_mul]
  exact sum_congr rfl fun I hI => by rw [mul_smul_comm, smul_mul_assoc, h.deg, deg_sum_iff_lem.1 hI]

theorem mvpoly_poly_eq_lem : CoreArithmeticHomNs2 G A (1 : (σ → K) → M.toCoreArithmeticNs170.matrixLinearDef_1282) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by
    rw [MvPowerSeries.coeff_one]
    split_ifs with hI
    · simp [hI]
    · simp
  up τ a b hab := by rw [Pi.one_apply, mul_one, G.matrix_linear_eq_zero_lem_1342 a b hab.ne']
  poly τ a k := by
    rw [Pi.one_apply, mul_one, coeff_eq_zero_lem_218]
    split_ifs with hk
    · simp [hk, G.idem]
    · rw [G.matrix_linear_eq_zero_lem_1342 a _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]

private theorem core_arithmetic_eq_zero_lem_8 (h : CoreArithmeticHomNs2 G A f c) (h' : CoreArithmeticHomNs2 G A g d) (τ : σ → K) {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : CoreArithmeticHomNs2 G A f c) (h' : CoreArithmeticHomNs2 G A g d) : CoreArithmeticHomNs2 G A (f * g) (c * d) where
  zero := by simp [MvPowerSeries.coeff_mul, -MvPowerSeries.coeff_zero_eq_constantCoeff, h.zero, h'.zero]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun J matrix_eq_zero_lem_168 => ?_
    rw [← mul_assoc, h.deg, mul_assoc, h'.deg, mul_assoc, ← mem_antidiagonal.1 matrix_eq_zero_lem_168, map_add, Nat.cast_add, add_assoc]
  up τ a b hab := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ)]
    exact core_arithmetic_eq_zero_lem_406 G fun e => core_arithmetic_eq_zero_lem_8 h h' τ (by omega)
  poly τ a k := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ), sum_mem_lem_286, sum_mul,
      supp_sum_mem_lem_2 G ((antidiagonal k).image fun l => a + l.1) fun e he => core_arithmetic_eq_zero_lem_8 h h' τ ?_, sum_image ?_]
    · refine sum_congr rfl fun l hl => ?_
      have second := h'.poly τ (a + l.1) l.2
      have commute := h'.core_arithmetic_eq_lem_7824 τ (a + l.1) l.2
      rw [add_assoc, ← Nat.cast_add, mem_antidiagonal.1 hl] at second commute
      rw [h.poly, mul_assoc, ← mul_assoc (G.π _), second, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 (mem_coe.1 hl)
      have := mem_antidiagonal.1 (mem_coe.1 hl')
      simp only at e
      exact Prod.ext (by omega) (by omega)
    · by_contra matrix_linear_eq_zero_lem_1192
      exact he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), mem_antidiagonal.2 (by simp only; omega),
        by simp only; omega⟩)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun J _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end CoreArithmeticHomNs2

variable {G A}

theorem core_arithmetic_exists_lem_892 (l : List ((σ → K) → M.toCoreArithmeticNs170.matrixLinearDef_1282)) (h : ∀ f ∈ l, ∃ c, CoreArithmeticHomNs2 G A f c) :
    ∃ c, CoreArithmeticHomNs2 G A l.prod c :=
  List.prod_induction (fun f => ∃ c, CoreArithmeticHomNs2 G A f c) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩) ⟨1, CoreArithmeticHomNs2.mvpoly_poly_eq_lem⟩ h

theorem core_arithmetic_exists_lem_1216 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} {f : K → M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, CoreArithmeticHomNs2 G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.sum_eq_zero_lem_4 fun b => G.π (b - i) * u
  have deg : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.convex_measure_eq_lem_644 fun b => by
    rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (a + i) b with rfl | hb
    · rw [G.idem (a + i), hU, add_sub_cancel_right, G.idem]
    · rw [G.matrix_linear_eq_zero_lem_1342 _ _ hb, G.matrix_linear_eq_zero_lem_1342 a _ (by omega), zero_mul, zero_mul, mul_zero]
  refine ⟨coeffDef_38 j U, ?_, fun I a => ?_, fun τ a b hab => ?_, fun τ a k => ?_, fun τ => closed _ fun a b => ?_,
    fun I => ?_⟩
  · rw [coeff_eq_lem_164, ite_eq_left (by simp)]
    exact G.convex_measure_eq_lem_644 fun b => by rw [hU]; simp [diag]
  · rw [coeff_eq_lem_164]
    split_ifs with hI
    · rw [deg]
      conv_rhs => rw [hI, Finsupp.degree_single, Finsupp.single_eq_same]
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, deg_eq_lem_116, smul_mul_assoc, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf]
    exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [coeff_eq_lem_164]
    split_ifs
    · refine closed _ fun a b => ?_
      rw [mul_assoc, hU]
      exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
    · exact A.zero_mem

theorem core_arithmetic_eq_lem_18816 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K} (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.polynomial_rings_eq_lem_74 (fun i => t⁻¹ ^ i) * u * G.polynomial_rings_eq_lem_74 fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [core_arithmetic_eq_lem_2984]
  rcases lt_or_ge b a with hb | hb
  · rw [up a b hb, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem core_arithmetic_eq_lem_21448 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [mul_one, G.matrix_linear_eq_zero_lem_1342 a b hab.ne, zero_pow (by omega), zero_smul]
  · simp [diag, G.idem]
  · rw [mul_one, G.matrix_linear_eq_zero_lem_1342 a b hab.ne', up a b hab, smul_zero]

variable {G' : CoreArithmeticNs506 M} (h : ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i) (φ : ℤ → K)
include h

theorem abs_eq_zero_lem_338 {a b : ℤ} (hab : b < a) : G.π a * G'.polynomial_rings_eq_lem_74 φ * G.π b = 0 := core_arithmetic_eq_zero_lem_406 G' fun e => by
  rw [mul_assoc (G.π a), G'.convex_measure_eq_lem_7614, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_ge e a with he | he
  · rw [core_arithmetic_eq_zero_lem_724 h he, zero_mul, smul_zero]
  · rw [mul_assoc, core_arithmetic_eq_zero_lem_724 (fun i => (h i).symm) (hab.trans_le he), mul_zero, smul_zero]

theorem abs_eq_lem_1018 (a : ℤ) : G.π a * G'.polynomial_rings_eq_lem_74 φ * G.π a = φ a • G.π a := by
  rw [core_arithmetic_eq_zero_lem_186 G' a fun e he => ?_, mul_assoc (G.π a), G'.convex_measure_eq_lem_7614, mul_smul_comm, smul_mul_assoc, abs_eq_lem_632 h]
  rw [mul_assoc (G.π a), G'.convex_measure_eq_lem_7614, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_gt_of_ne he with he | he
  · rw [core_arithmetic_eq_zero_lem_724 h he, zero_mul, smul_zero]
  · rw [mul_assoc, core_arithmetic_eq_zero_lem_724 (fun i => (h i).symm) he, mul_zero, smul_zero]

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticHomNs
