module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs318PairCoreArithmeticEqPart2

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
  simp [Finsupp.degree_eq_sum]

theorem sum_mem_lem_286 (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp_rw [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨I, J, J'⟩ h <;>
    simp only [mem_sigma, mem_product, deg_sum_iff_lem, mem_antidiagonal, coe_sigma, Set.mem_sigma_iff,
      mem_coe] at h ⊢
  · exact ⟨by rw [← map_add, h.2, h.1], by simp⟩
  · exact ⟨by rw [map_add, h.2.1, h.2.2, h.1], by simp⟩
  · rw [h.2]
  · rw [h.2.1, h.2.2]
  · rw [← h.2, smul_mul_smul_comm]
    simp only [Finsupp.coe_add, Pi.add_apply, pow_add, prod_mul_distrib]

theorem coeff_eq_zero_lem_218 (τ : σ → K) (k : ℕ) :
    hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  simp [hom, MvPowerSeries.coeff_one, deg_sum_iff_lem, eq_comm]

def coeffDef_38 (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem coeff_eq_lem_164 (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (coeffDef_38 j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem deg_eq_lem_116 (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) :
    hom τ (coeffDef_38 j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (deg_sum_iff_lem.2 (Finsupp.degree_single _ _))]
  · simp [coeff_eq_lem_164, Finsupp.single_apply, pow_ite]
  · intro I hI coeff_ne_zero_of_val_lem
    have hk := deg_sum_iff_lem.1 hI
    rw [coeff_eq_lem_164, if_neg fun h' => coeff_ne_zero_of_val_lem (h'.trans (by
      rw [h', Finsupp.degree_single] at hk; rw [hk])), smul_zero]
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

theorem mvpoly_poly_eq_lem : CoreArithmeticHomNs2 G A (1 : (σ → K) → M.toCoreArithmeticNs170.matrixLinearDef_1282) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by rw [MvPowerSeries.coeff_one]; split_ifs with h <;> simp [h]
  up τ a b h := by rw [Pi.one_apply, mul_one, G.matrix_linear_eq_zero_lem_1342 _ _ h.ne']
  poly τ a k := by
    rw [coeff_eq_zero_lem_218, Pi.one_apply, mul_one]
    split_ifs with h
    · simp [h, G.idem]
    · rw [G.matrix_linear_eq_zero_lem_1342 _ _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by rw [MvPowerSeries.coeff_one]; split_ifs; exacts [A.one_mem, A.zero_mem]

private theorem core_arithmetic_eq_zero_lem_8 (h : CoreArithmeticHomNs2 G A f c) (h' : CoreArithmeticHomNs2 G A g d) (τ : σ → K) {a b e : ℤ}
    (he : e < a ∨ b < e) : G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : CoreArithmeticHomNs2 G A f c) (h' : CoreArithmeticHomNs2 G A g d) : CoreArithmeticHomNs2 G A (f * g) (c * d) where
  zero := by
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, sum_singleton, h.zero, h'.zero, one_mul]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, map_add, Nat.cast_add, ← add_assoc, ← mul_assoc, h.deg, mul_assoc,
      h'.deg, mul_assoc]
  up τ a b hb := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc]
    exact core_arithmetic_eq_zero_lem_406 G fun e => core_arithmetic_eq_zero_lem_8 h h' τ ((lt_or_ge e a).imp_right hb.trans_le)
  poly τ a k := by
    have hS : ∀ e ∉ (antidiagonal k).image fun l => a + (l.1 : ℤ), e < a ∨ a + k < e := by
      intro e he
      by_contra! hc
      refine he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), ?_, ?_⟩)
      · rw [mem_antidiagonal]; omega
      · dsimp only; omega
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc, supp_sum_mem_lem_2 G _ fun e he => core_arithmetic_eq_zero_lem_8 h h' τ (hS e he),
      sum_image ?_, sum_mem_lem_286, sum_mul]
    · refine sum_congr rfl fun l hl => ?_
      rw [h.poly, ← mem_antidiagonal.1 hl, Nat.cast_add, ← add_assoc, mul_assoc,
        ← mul_assoc (G.π _), h'.poly, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 hl
      have := mem_antidiagonal.1 hl'
      dsimp only at e
      exact Prod.ext (by omega) (by omega)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end CoreArithmeticHomNs2

variable {G A}

theorem core_arithmetic_exists_lem_892 (l : List ((σ → K) → M.toCoreArithmeticNs170.matrixLinearDef_1282)) (h : ∀ f ∈ l, ∃ c, CoreArithmeticHomNs2 G A f c) :
    ∃ c, CoreArithmeticHomNs2 G A l.prod c :=
  List.prod_induction _ (fun _ _ ⟨_, hc⟩ ⟨_, hd⟩ => ⟨_, hc.mul hd⟩) ⟨1, CoreArithmeticHomNs2.mvpoly_poly_eq_lem⟩ h

theorem core_arithmetic_exists_lem_1216 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} {f : K → M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, CoreArithmeticHomNs2 G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.sum_eq_zero_lem_4 fun b => G.π (b - i) * u
  have h_le_hyp_6554 : U 0 = 1 := G.convex_measure_eq_lem_644 fun b => by rw [hU, Nat.cast_zero, sub_zero, diag, one_mul]
  have h_step_hyp_21770 : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.convex_measure_eq_lem_644 fun b => by
    rw [mul_assoc, hU, mul_assoc (U i), G.sum_mem_lem_870, ← mul_assoc, ← mul_assoc, G.sum_mem_lem_870]
    split_ifs with h1 h2 h2 <;> first | omega | (rw [← h2, hU, add_sub_cancel_right]) | simp
  have h_mem_hyp_3324 : ∀ i, U i ∈ A := fun i => closed _ fun a b => by
    rw [mul_assoc, hU]
    exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
  refine ⟨coeffDef_38 j U, ⟨by simp [coeff_eq_lem_164, h_le_hyp_6554], fun I a => ?_, fun τ a b hab => ?_,
    fun τ a k => ?_, fun τ => ?_, fun I => ?_⟩⟩
  · rw [coeff_eq_lem_164]
    split_ifs with hI
    · rw [h_step_hyp_21770, hI]; simp
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, deg_eq_lem_116, smul_mul_assoc, hU, add_sub_cancel_right, add_sub_cancel_left,
      Int.toNat_natCast]
  · exact closed _ fun a b => by
      rw [hf]
      exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [coeff_eq_lem_164]
    split_ifs
    exacts [h_mem_hyp_3324 _, A.zero_mem]

theorem core_arithmetic_eq_lem_18816 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K}
    (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.polynomial_rings_eq_lem_74 (fun i => t⁻¹ ^ i) * u * G.polynomial_rings_eq_lem_74 fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [core_arithmetic_eq_lem_2984]
  rcases lt_or_ge b a with hab | hab
  · rw [up a b hab, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (by omega), neg_add_eq_sub]

theorem core_arithmetic_eq_lem_21448 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [mul_one]
  rcases lt_trichotomy b a with h | rfl | h
  · rw [G.matrix_linear_eq_zero_lem_1342 _ _ h.ne', up a b h, smul_zero]
  · rw [G.idem, sub_self, Int.toNat_zero, pow_zero, one_smul, diag]
  · rw [G.matrix_linear_eq_zero_lem_1342 _ _ h.ne, zero_pow (by omega), zero_smul]

variable {G' : CoreArithmeticNs506 M} (h : ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i) (φ : ℤ → K)
include h

private theorem core_arithmetic_eq_lem_17920 {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * G'.polynomial_rings_eq_lem_74 φ * G'.π e * G.π b = 0 := by
  rw [mul_assoc (G.π a), G'.convex_measure_eq_lem_7614, mul_smul_comm, smul_mul_assoc]
  rcases he with he | he
  · rw [core_arithmetic_eq_zero_lem_724 h he, zero_mul, smul_zero]
  · rw [mul_assoc, core_arithmetic_eq_zero_lem_724 (fun i => (h i).symm) he, mul_zero, smul_zero]

theorem abs_eq_zero_lem_338 {a b : ℤ} (hab : b < a) : G.π a * G'.polynomial_rings_eq_lem_74 φ * G.π b = 0 :=
  core_arithmetic_eq_zero_lem_406 G' fun e => core_arithmetic_eq_lem_17920 h φ ((lt_or_ge e a).imp_right hab.trans_le)

theorem abs_eq_lem_1018 (a : ℤ) : G.π a * G'.polynomial_rings_eq_lem_74 φ * G.π a = φ a • G.π a := by
  rw [core_arithmetic_eq_zero_lem_186 G' a fun d hd => core_arithmetic_eq_lem_17920 h φ (lt_or_gt_of_ne hd), mul_assoc (G.π a), G'.convex_measure_eq_lem_7614,
    mul_smul_comm, smul_mul_assoc, abs_eq_lem_632 h]

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticHomNs
