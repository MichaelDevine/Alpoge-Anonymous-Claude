import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsPolyNs4

section h_step_hyp_62010

variable {K : Type} [Field K]

noncomputable def polynomialRingsDef_1102 (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem polynomial_rings_eq_lem_708 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (polynomialRingsDef_1102 v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [polynomialRingsDef_1102, ← hn, WithTop.untopD_coe]

theorem polynomial_rings_eq_lem_6672 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    polynomialRingsDef_1102 v (x * y) = polynomialRingsDef_1102 v x + polynomialRingsDef_1102 v y := by
  have h := v.map_mul x y
  rw [polynomial_rings_eq_lem_708 v hx, polynomial_rings_eq_lem_708 v hy, polynomial_rings_eq_lem_708 v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem polynomial_rings_eq_zero_lem_104 (v : AddValuation K (WithTop ℤ)) : polynomialRingsDef_1102 v 1 = 0 := by
  have h := polynomial_rings_eq_lem_708 v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem polynomial_rings_eq_lem_2994 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    polynomialRingsDef_1102 v x⁻¹ = - polynomialRingsDef_1102 v x := by
  have h := polynomial_rings_eq_lem_6672 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, polynomial_rings_eq_zero_lem_104] at h
  omega

theorem polynomial_rings_eq_lem_1916 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    polynomialRingsDef_1102 v (x ^ n) = n * polynomialRingsDef_1102 v x := by
  induction n with
  | zero => simp [polynomial_rings_eq_zero_lem_104]
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_6672 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem polynomial_rings_eq_lem_4476 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    polynomialRingsDef_1102 v (x / y) = polynomialRingsDef_1102 v x - polynomialRingsDef_1102 v y := by
  rw [div_eq_mul_inv, polynomial_rings_eq_lem_6672 v hx (inv_ne_zero hy), polynomial_rings_eq_lem_2994 v hy]
  ring

theorem polynomial_rings_ne_zero_lem_524 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ polynomialRingsDef_1102 v (x + y) = polynomialRingsDef_1102 v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [polynomial_rings_eq_lem_708 v hxy, polynomial_rings_eq_lem_708 v hx] at e
  exact_mod_cast e

theorem polynomial_rings_ne_zero_lem_56 (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ polynomialRingsDef_1102 v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := polynomial_rings_eq_lem_708 v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem polynomial_rings_eq_lem_2352 (v1 v2 : AddValuation K (WithTop ℤ)) (h_step_hyp_35446 h_eq_hyp_3556 : K) (h1 : v1 h_step_hyp_35446 = 1)
    (h2 : v2 h_eq_hyp_3556 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨h_step_hyp_15080, e1⟩ := polynomial_rings_ne_zero_lem_56 v1 h1
  obtain ⟨h_sum_hyp_280, e2⟩ := polynomial_rings_ne_zero_lem_56 v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ polynomialRingsDef_1102 v2 a → 0 ≤ polynomialRingsDef_1102 v1 a := by
    intro a ha h
    have := H a (by rw [polynomial_rings_eq_lem_708 v2 ha]; exact_mod_cast h)
    rw [polynomial_rings_eq_lem_708 v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < polynomialRingsDef_1102 v1 a → 0 < polynomialRingsDef_1102 v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [polynomial_rings_eq_lem_2994 v2 ha]; omega)
    rw [polynomial_rings_eq_lem_2994 v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → polynomialRingsDef_1102 v2 y = 0 → polynomialRingsDef_1102 v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [polynomial_rings_eq_lem_2994 v2 hy]; omega)
    rw [polynomial_rings_eq_lem_2994 v1 hy] at a2
    omega
  have hπi : h_eq_hyp_3556⁻¹ ≠ 0 := inv_ne_zero h_sum_hyp_280
  have hr : 0 < polynomialRingsDef_1102 v2 h_step_hyp_35446 := P h_step_hyp_35446 h_step_hyp_15080 (by omega)
  have hs : 1 ≤ polynomialRingsDef_1102 v1 h_eq_hyp_3556 := by
    have h0 : 0 ≤ polynomialRingsDef_1102 v1 h_eq_hyp_3556 := H' h_eq_hyp_3556 h_sum_hyp_280 (by omega)
    by_contra hc
    have hz : polynomialRingsDef_1102 v1 h_eq_hyp_3556 = 0 := by omega
    have hx0 : h_step_hyp_35446 * h_eq_hyp_3556⁻¹ ^ ((polynomialRingsDef_1102 v2 h_step_hyp_35446).toNat + 1) ≠ 0 := mul_ne_zero h_step_hyp_15080 (pow_ne_zero _ hπi)
    have hpos : 0 < polynomialRingsDef_1102 v1 (h_step_hyp_35446 * h_eq_hyp_3556⁻¹ ^ ((polynomialRingsDef_1102 v2 h_step_hyp_35446).toNat + 1)) := by
      rw [polynomial_rings_eq_lem_6672 v1 h_step_hyp_15080 (pow_ne_zero _ hπi), polynomial_rings_eq_lem_1916 v1 hπi, polynomial_rings_eq_lem_2994 v1 h_sum_hyp_280, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [polynomial_rings_eq_lem_6672 v2 h_step_hyp_15080 (pow_ne_zero _ hπi), polynomial_rings_eq_lem_1916 v2 hπi, polynomial_rings_eq_lem_2994 v2 h_sum_hyp_280, e2] at h3
    have h4 : ((polynomialRingsDef_1102 v2 h_step_hyp_35446).toNat : ℤ) = polynomialRingsDef_1102 v2 h_step_hyp_35446 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → polynomialRingsDef_1102 v1 x = polynomialRingsDef_1102 v2 x * polynomialRingsDef_1102 v1 h_eq_hyp_3556 := by
    intro x hx
    rcases le_or_gt 0 (polynomialRingsDef_1102 v2 x) with hk | hk
    · have hy : x * h_eq_hyp_3556⁻¹ ^ (polynomialRingsDef_1102 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((polynomialRingsDef_1102 v2 x).toNat : ℤ) = polynomialRingsDef_1102 v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [polynomial_rings_eq_lem_6672 v2 hx (pow_ne_zero _ hπi), polynomial_rings_eq_lem_1916 v2 hπi, polynomial_rings_eq_lem_2994 v2 h_sum_hyp_280, e2, h4]; ring)
      rw [polynomial_rings_eq_lem_6672 v1 hx (pow_ne_zero _ hπi), polynomial_rings_eq_lem_1916 v1 hπi, polynomial_rings_eq_lem_2994 v1 h_sum_hyp_280, h4] at this
      linarith
    · have hy : x * h_eq_hyp_3556 ^ (-polynomialRingsDef_1102 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ h_sum_hyp_280)
      have h4 : ((-polynomialRingsDef_1102 v2 x).toNat : ℤ) = -polynomialRingsDef_1102 v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [polynomial_rings_eq_lem_6672 v2 hx (pow_ne_zero _ h_sum_hyp_280), polynomial_rings_eq_lem_1916 v2 h_sum_hyp_280, e2, h4]; ring)
      rw [polynomial_rings_eq_lem_6672 v1 hx (pow_ne_zero _ h_sum_hyp_280), polynomial_rings_eq_lem_1916 v1 h_sum_hyp_280, h4] at this
      linarith
  have hs1 : polynomialRingsDef_1102 v1 h_eq_hyp_3556 = 1 := by
    have := key h_step_hyp_35446 h_step_hyp_15080
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [polynomial_rings_eq_lem_708 v1 hx, polynomial_rings_eq_lem_708 v2 hx, key x hx, hs1, mul_one]

theorem card_dvd_lem (v1 v2 : AddValuation K (WithTop ℤ)) (h_step_hyp_35446 h_eq_hyp_3556 : K) (h1 : v1 h_step_hyp_35446 = 1)
    (h2 : v2 h_eq_hyp_3556 = 1) (coeff_ne_zero_of_val_lem : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ polynomialRingsDef_1102 v1 x < 0 ∧ 0 < polynomialRingsDef_1102 v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_2352 v1 v2 h_step_hyp_35446 h_eq_hyp_3556 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_2352 v2 v1 h_eq_hyp_3556 h_step_hyp_35446 h2 h1 hc).symm
  obtain ⟨a, matrix_linear_eq_lem_2406, polynomial_rings_lt_lem_106⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at polynomial_rings_lt_lem_106
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hb2
  rw [polynomial_rings_eq_lem_708 v2 ha0] at matrix_linear_eq_lem_2406
  rw [polynomial_rings_eq_lem_708 v1 ha0] at polynomial_rings_lt_lem_106
  rw [polynomial_rings_eq_lem_708 v1 polynomial_rings_eq_lem_496] at hb1
  rw [polynomial_rings_eq_lem_708 v2 polynomial_rings_eq_lem_496] at hb2
  norm_cast at matrix_linear_eq_lem_2406 polynomial_rings_lt_lem_106 hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 polynomial_rings_eq_lem_496, ?_, ?_⟩ <;> rw [polynomial_rings_eq_lem_4476 _ ha0 polynomial_rings_eq_lem_496] <;> omega

theorem witt_subspace_le_of_matrix_zmod_lem {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ polynomialRingsDef_1102 (nu j) x < 0 ∧ ∀ i ∈ S, 0 < polynomialRingsDef_1102 (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := polynomial_rings_ne_zero_lem_56 (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [polynomial_rings_eq_lem_2994 _ hp, e]
    norm_num
  | insert k S h_step_hyp_19120 ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, polynomial_rings_eq_lem_496, hbj, h_le_hyp_774⟩ :=
      card_dvd_lem (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |polynomialRingsDef_1102 (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -polynomialRingsDef_1102 (nu i) b < n := by
      intro i hi
      have h1 : |polynomialRingsDef_1102 (nu i) b| ≤ ∑ i ∈ S, |polynomialRingsDef_1102 (nu i) b| :=
        Finset.single_le_sum (f := fun i => |polynomialRingsDef_1102 (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |polynomialRingsDef_1102 (nu i) b|) ≤ ((∑ i ∈ S, |polynomialRingsDef_1102 (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (polynomialRingsDef_1102 (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ polynomialRingsDef_1102 (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han polynomial_rings_eq_lem_496, ?_, ?_⟩
      · rw [polynomial_rings_eq_lem_6672 _ han polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_1916 _ ha0]
        nlinarith
      · intro i hi
        rw [polynomial_rings_eq_lem_6672 _ han polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_1916 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ i, polynomialRingsDef_1102 (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ polynomialRingsDef_1102 (nu i) (a ^ n + 1) = n * polynomialRingsDef_1102 (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, polynomial_rings_eq_lem_708 _ han, polynomial_rings_eq_lem_1916 _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * polynomialRingsDef_1102 (nu i) a < 0)
        obtain ⟨h1, h2⟩ := polynomial_rings_ne_zero_lem_524 (nu i) han hlt
        exact ⟨h1, by rw [h2, polynomial_rings_eq_lem_1916 _ ha0]⟩
      have small : ∀ i ∈ S, polynomialRingsDef_1102 (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, polynomial_rings_eq_lem_708 _ han, polynomial_rings_eq_lem_1916 _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * polynomialRingsDef_1102 (nu i) a)
        obtain ⟨_, h2⟩ := polynomial_rings_ne_zero_lem_524 (nu i) one_ne_zero hlt
        rw [add_comm, h2, polynomial_rings_eq_zero_lem_104]
      obtain ⟨core_arithmetic_exists_lem_828, hdj⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 j haj
      have hdk := (matrix_linear_mem_of_mvpoly_poly_lem_134 k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han polynomial_rings_eq_lem_496) core_arithmetic_exists_lem_828, ?_, ?_⟩
      · rw [polynomial_rings_eq_lem_4476 _ (mul_ne_zero han polynomial_rings_eq_lem_496) core_arithmetic_exists_lem_828, polynomial_rings_eq_lem_6672 _ han polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_1916 _ ha0, hdj]
        linarith
      · intro i hi
        rw [polynomial_rings_eq_lem_4476 _ (mul_ne_zero han polynomial_rings_eq_lem_496) core_arithmetic_exists_lem_828, polynomial_rings_eq_lem_6672 _ han polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_1916 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end h_step_hyp_62010

end AbelianHeightsNs446.X.PolynomialRingsPolyNs4

namespace AbelianHeightsNs446.X.PolynomialRingsPolyNs4

section Poly

open Polynomial

variable {ackermannBound K : Type} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

theorem polynomial_rings_le_lem_1720 (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : ackermannBound, c ≠ 0 → v (algebraMap ackermannBound K c) = 0) (hs : 0 ≤ v σ) (p : ackermannBound[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem polynomial_rings_eq_zero_of_irred_lem (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : ackermannBound, c ≠ 0 → v (algebraMap ackermannBound K c) = 0) (hs : 0 ≤ v σ) {q f : ackermannBound[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (polynomial_rings_le_lem_1720 σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (polynomial_rings_le_lem_1720 σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (polynomial_rings_le_lem_1720 σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem polynomial_rings_ne_zero_lem_490 {σ : K} (matrix_linear_mem_lem_1702 : Transcendental ackermannBound σ) {p : ackermannBound[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp matrix_linear_mem_lem_1702 p h)

theorem polynomial_rings_eq_of_irred_lem_4 (σ : K) (matrix_linear_mem_lem_1702 : Transcendental ackermannBound σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : ackermannBound, c ≠ 0 → v (algebraMap ackermannBound K c) = 0) (hs : 0 ≤ v σ) {q : ackermannBound[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : ackermannBound[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : polynomialRingsDef_1102 v (aeval σ (q ^ n * f1)) = n * polynomialRingsDef_1102 v (aeval σ q) := by
  have polynomial_rings_eq_lem_1442 := polynomial_rings_ne_zero_lem_490 matrix_linear_mem_lem_1702 hq.ne_zero
  have core_arithmetic_eq_zero_lem_46 := polynomial_rings_ne_zero_lem_490 matrix_linear_mem_lem_1702 hf1
  rw [map_mul, map_pow, polynomial_rings_eq_lem_6672 v (pow_ne_zero _ polynomial_rings_eq_lem_1442) core_arithmetic_eq_zero_lem_46, polynomial_rings_eq_lem_1916 v polynomial_rings_eq_lem_1442]
  have h := polynomial_rings_eq_zero_of_irred_lem σ v h0 hs hq hqv hnd
  rw [polynomial_rings_eq_lem_708 v core_arithmetic_eq_zero_lem_46] at h
  have h' : polynomialRingsDef_1102 v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem polynomial_rings_lt_lem_48 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < polynomialRingsDef_1102 v x := by
  rw [polynomial_rings_eq_lem_708 v hx] at h
  exact_mod_cast h

theorem polynomial_rings_le_of_irred_lem (σ : K) (matrix_linear_mem_lem_1702 : Transcendental ackermannBound σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (matrix_linear_le_lem_662 : ∀ c : ackermannBound, c ≠ 0 → v1 (algebraMap ackermannBound K c) = 0) (hs1 : 0 ≤ v1 σ)
    (h_ne_hyp_266 : ∀ c : ackermannBound, c ≠ 0 → v2 (algebraMap ackermannBound K c) = 0) (det_eq_lem_132 : 0 ≤ v2 σ) {q : ackermannBound[X]}
    (hq : Irreducible q) (polynomial_rings_eq_lem_774 : 0 < v1 (aeval σ q)) (norm_le_lem_540 : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin ackermannBound {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ackermannBound) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, finrank_le_lem_260, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have h_ne_zero_hyp_1010 : s1 ≠ 0 := by rintro rfl; exact finrank_le_lem_260 (dvd_zero _)
  have hR := polynomial_rings_ne_zero_lem_490 matrix_linear_mem_lem_1702 hr
  have hS := polynomial_rings_ne_zero_lem_490 matrix_linear_mem_lem_1702 hs
  have polynomial_rings_eq_lem_1442 := polynomial_rings_ne_zero_lem_490 matrix_linear_mem_lem_1702 hq.ne_zero
  have e1 := polynomial_rings_lt_lem_48 v1 polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774
  have e2 := polynomial_rings_lt_lem_48 v2 polynomial_rings_eq_lem_1442 norm_le_lem_540
  rw [polynomial_rings_eq_lem_708 v1 (div_ne_zero hR hS), polynomial_rings_eq_lem_4476 v1 hR hS,
    polynomial_rings_eq_of_irred_lem_4 σ matrix_linear_mem_lem_1702 v1 matrix_linear_le_lem_662 hs1 hq polynomial_rings_eq_lem_774 a hr1 hra,
    polynomial_rings_eq_of_irred_lem_4 σ matrix_linear_mem_lem_1702 v1 matrix_linear_le_lem_662 hs1 hq polynomial_rings_eq_lem_774 b h_ne_zero_hyp_1010 finrank_le_lem_260] at h
  rw [polynomial_rings_eq_lem_708 v2 (div_ne_zero hR hS), polynomial_rings_eq_lem_4476 v2 hR hS,
    polynomial_rings_eq_of_irred_lem_4 σ matrix_linear_mem_lem_1702 v2 h_ne_hyp_266 det_eq_lem_132 hq norm_le_lem_540 a hr1 hra,
    polynomial_rings_eq_of_irred_lem_4 σ matrix_linear_mem_lem_1702 v2 h_ne_hyp_266 det_eq_lem_132 hq norm_le_lem_540 b h_ne_zero_hyp_1010 finrank_le_lem_260]
  have h' : (0 : ℤ) ≤ a * polynomialRingsDef_1102 v1 (aeval σ q) - b * polynomialRingsDef_1102 v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * polynomialRingsDef_1102 v2 (aeval σ q) - b * polynomialRingsDef_1102 v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end AbelianHeightsNs446.X.PolynomialRingsPolyNs4

namespace AbelianHeightsNs446.X.PolynomialRingsPolyNs4

section Count

open Polynomial

variable {ackermannBound K : Type} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

theorem polynomial_rings_eq_zero_lem_254 (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset ackermannBound[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem polynomial_rings_prop_lem_1280 (σ : K) (matrix_linear_mem_lem_1702 : Transcendental ackermannBound σ)
    [FiniteDimensional (IntermediateField.adjoin ackermannBound {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := ackermannBound) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : ackermannBound[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin ackermannBound {σ}) K := by
  classical
  set L := IntermediateField.adjoin ackermannBound {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ polynomialRingsDef_1102 (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < polynomialRingsDef_1102 (nu i) x :=
    fun j => witt_subspace_le_of_matrix_zmod_lem nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨ideal_zmod_eventually_lem, h_step_hyp_22462, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image T (fun i => polynomialRingsDef_1102 (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have h_ne_zero_hyp_322 : g ideal_zmod_eventually_lem ≠ 0 := (Finset.mem_filter.mp h_step_hyp_22462).2
    have h_ne_zero_hyp_1098 : (g ideal_zmod_eventually_lem : K) ≠ 0 := by simpa using h_ne_zero_hyp_322
    have h_step_hyp_40776 : ∀ i : G, 0 ≤ nu ideal_zmod_eventually_lem.1 ((g i : K) / (g ideal_zmod_eventually_lem : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have h_ne_zero_hyp_294 : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := artin_galois_exists_of_submodule_matrix_lem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g ideal_zmod_eventually_lem : K)) := by
        rw [polynomial_rings_eq_lem_708 _ (div_ne_zero h_ne_zero_hyp_294 h_ne_zero_hyp_1098), polynomial_rings_eq_lem_4476 _ h_ne_zero_hyp_294 h_ne_zero_hyp_1098]
        exact_mod_cast sub_nonneg.mpr hmi
      exact polynomial_rings_le_of_irred_lem σ matrix_linear_mem_lem_1702 (nu j.1) (nu ideal_zmod_eventually_lem.1) (hP j.1).1 (hP j.1).2.1 (hP ideal_zmod_eventually_lem.1).1
        (hP ideal_zmod_eventually_lem.1).2.1 hq (hG j.1 j.2) (hG ideal_zmod_eventually_lem.1 ideal_zmod_eventually_lem.2) (L.div_mem (g i).2 (g ideal_zmod_eventually_lem).2) h1
    have h_step_hyp_1454 : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g ideal_zmod_eventually_lem : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g ideal_zmod_eventually_lem : K)) * x i.1
          = (g ideal_zmod_eventually_lem : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [h_step_hyp_1454, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ideal_zmod_eventually_lem), div_self h_ne_zero_hyp_1098, one_mul] at hsum
    have hneg : nu ideal_zmod_eventually_lem.1 (x ideal_zmod_eventually_lem.1) < 0 := by
      rw [polynomial_rings_eq_lem_708 _ (hx0 ideal_zmod_eventually_lem.1)]
      exact_mod_cast hxj ideal_zmod_eventually_lem.1
    have hlt : nu ideal_zmod_eventually_lem.1 (x ideal_zmod_eventually_lem.1) <
        nu ideal_zmod_eventually_lem.1 (∑ i ∈ Finset.univ.erase ideal_zmod_eventually_lem, ((g i : K) / (g ideal_zmod_eventually_lem : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 ideal_zmod_eventually_lem.1))
      intro i hi
      have hij : i.1 ≠ ideal_zmod_eventually_lem.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu ideal_zmod_eventually_lem.1 (x i.1) := by
        rw [polynomial_rings_eq_lem_708 _ (hx0 i.1)]
        exact_mod_cast hxi i.1 ideal_zmod_eventually_lem.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu ideal_zmod_eventually_lem.1 (x ideal_zmod_eventually_lem.1) < 0 := hneg
        _ < nu ideal_zmod_eventually_lem.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (h_step_hyp_40776 i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 ideal_zmod_eventually_lem.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem polynomial_rings_eq_lem_292 : AbelianHeightsNs446.X.IsPolyFinrankNatDegNeZeroPred := by
  intro ackermannBound K _ _ _ _ σ matrix_linear_mem_lem_1702 hfin N ρ cont_eq_lem_108 hN IsPolyCoeffNatDegLePred6 hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (polynomial_rings_le_lem_1720 σ (nu j) (hP j).1 (hP j).2.1 q)
    have mvpoly_poly_tot_deg_le_lem_206 := polynomial_rings_eq_zero_lem_254 σ (nu j) _ hz
    obtain ⟨r, hr, h_mem_hyp_258⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : ackermannBound[X])) = 0 := by
      rw [← h_mem_hyp_258, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, mvpoly_poly_tot_deg_le_lem_206, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f h_prime_spectrum_val_lt_hyp h_finrank_le_hyp_114 using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => h_prime_spectrum_val_lt_hyp j)
  have h_mem_hyp_3096 : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (polynomial_rings_prop_lem_1280 σ matrix_linear_mem_lem_1702 nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact h_finrank_le_hyp_114 j
  have h_mem_hyp_1064 : T.card ≤ cont_eq_lem_108 := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ IsPolyCoeffNatDegLePred6)
    have h_finrank_le_hyp_42 : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [h_finrank_le_hyp_42]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ h_mem_hyp_3096
    _ ≤ cont_eq_lem_108 * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h_mem_hyp_1064

end Count

end AbelianHeightsNs446.X.PolynomialRingsPolyNs4

namespace AbelianHeightsNs446.X

theorem polynomial_rings_eq_lem_1844 : IsPolyFinrankNatDegNeZeroPred := PolynomialRingsPolyNs4.polynomial_rings_eq_lem_292

end AbelianHeightsNs446.X
