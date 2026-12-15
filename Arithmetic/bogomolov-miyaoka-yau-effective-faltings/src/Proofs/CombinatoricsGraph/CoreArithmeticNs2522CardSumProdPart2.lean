import Proofs.SchemesCurves.TorusFourierNs22SumProdEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart5
import Proofs.PolynomialRings.CoreArithmeticNs2522WittSubspace2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : MatrixStruct42 (Fin h)}

theorem card_sum_prod_eq_lem_6 (hW : ComplexAnalyticNs12 W) (r₀ : r ≠ 0) :
    ∃ c : CoreArithmeticStruct10 (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → MatrixStruct42 (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, complex_analytic_prop_lem_48 1 (β j) (matrixDef_518 W) (A j) =
        ∑ b, wittSubspaceDef_304 (c b) * wittSubspaceDef_304 ((-r : ℤ) * wittSubspaceDef_82 (matrixDef_680 b) δ) * ∏ j,
          complex_analytic_prop_lem_48 1 (β j - δ + matrixDef_680 b) (matrixDef_518 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (schemes_curves_eq_lem_1198 hW r₀).norm_sum_exists_of_card_lem
  have dense : DenseRange (wittSubspaceDef_998 : WittSubspaceStruct296 (Fin h) → MatrixStruct42 (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.complex_analytic_prop_lem_72.cont_eq_lem_16
  have real (a : Fin (2 * r) → MatrixStruct42 (Fin h)) :
    (r : ℂ) ^ h * ∏ i, matrixDef_518 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, wittSubspaceDef_304 (c b + wittSubspaceDef_82 (matrixDef_680 b) (∑ j, a j)) * ∏ i,
        matrixDef_518 W (a i + matrixDef_680 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold wittSubspaceDef_304 wittSubspaceDef_82
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (wittSubspaceDef_998 : WittSubspaceStruct296 (Fin h) → MatrixStruct42 (Fin h)) matrix_linear_eq_zero_lem_906
    have sum : wittSubspaceDef_998 (∑ j, a j) = ∑ j, wittSubspaceDef_998 (a j) := map_sum ρ _ _
    have sub (u v) : wittSubspaceDef_998 (u - v) = wittSubspaceDef_998 u - wittSubspaceDef_998 v := map_sub ρ u v
    have form (u v : WittSubspaceStruct296 (Fin h)) :
      ((wittSubspaceDef_194 u v : ℚ) : ℂ) = wittSubspaceDef_82 (wittSubspaceDef_998 u) (wittSubspaceDef_998 v) := by
        rw [matrix_linear_eq_lem_5772, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, core_arithmetic_lt_lem_550, sum, matrix_linear_eq_zero_lem_906, matrix_linear_eq_lem_6674,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ matrix_eq_zero_lem_168 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq matrix_eq_zero_lem_168).symm
  have s₁ (A : J → MatrixStruct42 (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => matrixDef_518 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    matrixDef_518 W (A j - B + (β j - δ) + matrixDef_680 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [complex_analytic_prop_lem_48, Finset.prod_mul_distrib, ← sum_prod_mem_lem_238, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
  congr 2
  let σ := LinearMap.mk₂ ℝ (wittSubspaceDef_82 : MatrixStruct42 (Fin h) → _) core_arithmetic_eq_lem_16490
    (fun t a b => core_arithmetic_eq_lem_12668 a b t) core_arithmetic_eq_lem_17964
    fun t a b => core_arithmetic_eq_lem_21946 a b t
  have : ∑ j, σ (β j) (A j) + σ (matrixDef_680 b) ((r : ℝ) • -(B + δ)) = -r * σ
    (matrixDef_680 b) δ + ∑ j, σ (β j - δ + matrixDef_680 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def combinatoricsGraphDef_254 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ MatrixStruct42 (Fin h) :=
  .mk' (core_arithmetic_eq_lem_118 k) fun a b => by rw [core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_298, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]

theorem combinatorics_graph_eq_lem_2594 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    core_arithmetic_eq_lem_118 (r * k) (k • l) = core_arithmetic_eq_lem_118 r l := by
  rw [core_arithmetic_eq_lem_118, ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), core_arithmetic_eq_lem_118]

theorem combinatorics_graph_exists_lem_234 (l) : coreArithmeticDef_1590 W κ k (-z) l = coreArithmeticDef_1590 W κ k z (-l) := by
  rw [coreArithmeticDef_1590, coreArithmeticDef_1590, show core_arithmetic_eq_lem_118 k (-l) = -core_arithmetic_eq_lem_118 k l from map_neg
    (combinatoricsGraphDef_254 h k) l, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48,
    ← complex_analytic_eq_lem_130, neg_add, neg_neg, core_arithmetic_eq_zero_lem_1002, core_arithmetic_eq_lem_17940,
      core_arithmetic_eq_lem_17940, neg_neg, core_arithmetic_eq_zero_lem_1002]

namespace CoreArithmeticNs76

theorem combinatorics_graph_exists_lem (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * coreArithmeticDef_1590 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.artin_galois_ne_zero_lem (x := core_arithmetic_eq_lem_118 (r * k) l) (matrix_linear_eq_lem_12716 (core_arithmetic_prop_lem_2208 l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [coreArithmeticDef_1590, show core_arithmetic_eq_lem_118 _ (l + k • p) = core_arithmetic_eq_lem_118 _ l + core_arithmetic_eq_lem_118 _ (k • p) from map_add
    (combinatoricsGraphDef_254 h _) _ _,
    combinatorics_graph_eq_lem_2594 k₀, complex_analytic_prop_lem_48, complex_analytic_eq_zero_lem_40, zero_add]
  simpa [matrix_linear_ne_zero_lem_794] using e

theorem sum_prod_mem_lem_18 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → MatrixStruct42 (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : CoreArithmeticStruct10 (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, coreArithmeticDef_1590 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          coreArithmeticDef_1590 W κ (r * k) (A i - B) (l i - d + k • coreArithmeticDef_2590 c) ^ m i := by
  obtain ⟨c, hc⟩ := card_sum_prod_eq_lem_6 hW r₀
  let t := combinatoricsGraphDef_254 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : CoreArithmeticStruct10 (Fin h) r) (i) :
    core_arithmetic_eq_lem_118 (r * k) (l i - d + k • coreArithmeticDef_2590 c) = t (l i) - t d + matrixDef_680 c := by
    rw [core_arithmetic_eq_lem_22874, ← map_sub, ← core_arithmetic_eq_lem_118,
      ← show t (k • coreArithmeticDef_2590 c) = _ from combinatorics_graph_eq_lem_2594 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.core_arithmetic_mem_lem_1094
      (core_arithmetic_prop_lem_3350 a)
    (matrix_linear_eq_lem_12716 (core_arithmetic_prop_lem_2208 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [coreArithmeticDef_1590, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end CoreArithmeticNs76

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : MatrixStruct42 (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem CoreArithmeticNs18.combinatorics_graph_ne_zero_lem_226 (h : CoreArithmeticNs18 R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem CoreArithmeticNs18.congr (h : CoreArithmeticNs18 R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : CoreArithmeticNs18 R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem core_arithmetic_ne_zero_of_sum_lem_2 [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace CoreArithmeticNs76

theorem core_arithmetic_eq_lem_14484 (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) :
    CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.combinatorics_graph_exists_lem r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.core_arithmetic_mem_lem_1186 (pow_ne_zero 2 r₀)
      (core_arithmetic_eq_zero_lem_726 ▸ core_arithmetic_prop_lem_2208 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem core_arithmetic_mem_lem_1302 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (hr : 2 ≤ r)
    (hx : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) x) ν) (hz : ∀ l,
      coreArithmeticDef_1590 W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    coreArithmeticDef_1590 W κ (r ^ 2) (x + z) l * coreArithmeticDef_1590 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.core_arithmetic_eq_lem_14484 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨h_step_hyp_23374, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.combinatorics_graph_exists_lem r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.combinatorics_graph_exists_lem r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.sum_prod_mem_lem_18 hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    combinatorics_graph_exists_lem_234] at sum
  have := mul_mem
    (mul_mem (mul_mem (core_arithmetic_ne_zero_of_sum_lem_2 sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem core_arithmetic_exists_lem_98 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (hr : 2 ≤ r)
    (hx : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) x) ν)
      (hz : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) z) ν') :
    ∃ ξ val_fld_48, CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) (x + z)) ξ ∧
      CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) (x - z)) val_fld_48 ∧
      ξ * val_fld_48 = ν ^ 2 * ν' ^ 2 := by
  have mem := b.core_arithmetic_mem_lem_1302 hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', coreArithmeticDef_1590 W κ (r ^ 2) (x + z) l * coreArithmeticDef_1590 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (coreArithmeticDef_1590 W κ (r ^ 2) (x + z) l * coreArithmeticDef_1590 W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.core_arithmetic_eq_lem_14484 r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨h_step_hyp_23374, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.combinatorics_graph_exists_lem r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.sum_prod_mem_lem_18 hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, combinatorics_graph_exists_lem_234, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      core_arithmetic_exists_lem_26 (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', h_step_hyp_23374, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem core_arithmetic_prop_lem_1162 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (hr : 2 ≤ r)
    (hz : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) z) ν) (n : ℕ) :
    CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.core_arithmetic_eq_lem_14484 (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, val_fld_48, g, g', e⟩ := b.core_arithmetic_exists_lem_98 hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have h_step_hyp_23374 := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / val_fld_48 := by
      rw [div_eq_div_iff h_step_hyp_23374 g'.1, e]
      ring
    exact g.congr h_step_hyp_23374 (this ▸ h₀.combinatorics_graph_ne_zero_lem_226 g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.combinatorics_graph_ne_zero_lem_226 h₀.2.1)

theorem core_arithmetic_mem_lem_890 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (hr : 2 ≤ r)
    (hz : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    coreArithmeticDef_1590 W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.core_arithmetic_prop_lem_1162 hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.combinatorics_graph_exists_lem s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.combinatorics_graph_exists_lem s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.sum_prod_mem_lem_18 hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      coreArithmeticDef_1590 W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        coreArithmeticDef_1590 W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, coreArithmeticDef_1590, mul_comm (s + 1), combinatorics_graph_eq_lem_2594 s.add_one_ne_zero,
        coreArithmeticDef_1590]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (core_arithmetic_ne_zero_of_sum_lem_2 sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • coreArithmeticDef_2590 a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (coreArithmeticDef_2590 a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (coreArithmeticDef_2590 a + p') - (p + (2 * s) • p'))) (by
          module), combinatorics_graph_exists_lem_234, combinatorics_graph_exists_lem_234]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have h_step_hyp_23374 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem polynomial_rings_exists_lem_4 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (hr : 2 ≤ r) (z) :
    ∃ l, coreArithmeticDef_1590 W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.complex_analytic_prop_lem_72.core_arithmetic_ne_zero_lem_12 hW
    (hW.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 hW z) hW.complex_analytic_ne_zero_lem_10 fun e =>
    hW.complex_analytic_ne_zero_lem_10 (funext fun y =>
    by simpa [complex_analytic_prop_lem_48, matrix_linear_ne_zero_lem_250] using congrFun e (y - z)))
  have inf_place_fld_8 : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : matrixDef_518 W y ≠ 0) : CoreArithmeticNs18 ⊤ (coreArithmeticDef_1590 W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero inf_place_fld_8 (by rwa [core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_726, smul_zero, core_arithmetic_eq_lem_23008]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).core_arithmetic_exists_lem_98 hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end CoreArithmeticNs76

end CoreArithmeticNs2522

end
