import Proofs.AbelianHeights.LeMatrixLinearExists
import Proofs.CombinatoricsGraph.MatrixLinearNs2298CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs748MatrixLinearNs1146
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.MatrixLinearNs2404
open Matrix
theorem matrix_linear_eq_lem_1290 (hC : OptimalSubvarieties.MatrixLinearNs1698.SubmoduleCardAbsStruct2) : OptimalSubvarieties.MatrixLinearNs748.SubmoduleMatrixCardStruct6 := by
  intro m n _ _ R₀ hB₀ β β'
  obtain ⟨e, h_le_hyp_11092, he⟩ := hC (m × n) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_11092
  have h_le_hyp_1686 : Fintype.card m * Fintype.card n ≤ CoreArithmeticNs1418.E 1 R₀ := (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  set s := Fintype.card m * Fintype.card n with hs
  refine ⟨(s + 4) * e, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), ?_⟩
  clear β β' h_le_hyp_11092 h_le_hyp_1686 hB₀
  intro X 𝒮 x hx hS
  choose hab E Z h_step_hyp_4904 h_step_hyp_42726 h_step_hyp_30520 using hS
  set N : ℕ := (s + 1) * (X + 1) ^ 3 with hN
  let A : 𝒮 → m × n → ℤ := fun i k => (E i.1 i.2 : ℤ) * i.1 k.1 k.2
  let B : 𝒮 → ℤ := fun i => Z i.1 i.2
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ a (ha : a ∈ 𝒮), (E a ha : ℝ) * ∑ i, ∑ j, (a i j : ℝ) * (x i j).re = Z a ha := by
    intro a ha
    have h := congrArg Complex.re (h_step_hyp_30520 a ha)
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hNX : (N + 2) ^ e ≤ (X + 2) ^ ((s + 4) * e) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc N + 2 ≤ (s + 2) * (X + 2) ^ 3 := by
          have h1 : (X + 1) ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 2 ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h3 := Nat.mul_le_mul_left (s + 1) h1
          rw [hN]
          nlinarith
      _ ≤ (X + 2) ^ (s + 1) * (X + 2) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc s + 2 ≤ 2 ^ (s + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s + 1))
            _ ≤ (X + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ = (X + 2) ^ (s + 4) := by rw [← pow_add]
  have h_step_hyp_30444 : X * X ≤ N := by
    rw [hN]
    calc X * X ≤ (X + 1) ^ 3 := by nlinarith [Nat.zero_le X]
      _ ≤ (s + 1) * (X + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_hyp_5052 : s * (X * X * X) ≤ N := by
    rw [hN]
    apply Nat.mul_le_mul (Nat.le_succ s)
    calc X * X * X = X ^ 3 := by ring
      _ ≤ (X + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i, |B i| ≤ N ∧ ∀ k, |A i k| ≤ N := by
    rintro ⟨a, ha⟩
    constructor
    · have hS1 : |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ ∑ i : m, ∑ j : n, (X : ℝ) * X := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have hai : |(a i j : ℝ)| ≤ (X : ℝ) := by exact_mod_cast hab a ha i j
        exact mul_le_mul hai (hx i j) (abs_nonneg _) (Nat.cast_nonneg _)
      have hS2 : ∑ i : m, ∑ j : n, (X : ℝ) * X = (s : ℝ) * (X * X) := by
        simp [Finset.sum_const, hs]; ring
      have hR : |(Z a ha : ℝ)| ≤ (N : ℝ) := by
        rw [← core_arithmetic_eq_of_has_deriv_lem_2 a ha, abs_mul, Nat.abs_cast]
        have hE : (E a ha : ℝ) ≤ X := by exact_mod_cast h_step_hyp_42726 a ha
        calc (E a ha : ℝ) * |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ (X : ℝ) * ((s : ℝ) * (X * X)) := by
              rw [← hS2]; exact mul_le_mul hE hS1 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = ((s * (X * X * X) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ N := by exact_mod_cast h_le_hyp_5052
      exact_mod_cast hR
    · intro k
      simp only [A, abs_mul, Nat.abs_cast]
      have h1 : (E a ha : ℤ) ≤ X := by exact_mod_cast h_step_hyp_42726 a ha
      have h2 := hab a ha k.1 k.2
      calc (E a ha : ℤ) * |a k.1 k.2| ≤ (X : ℤ) * X :=
            mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ N := by exact_mod_cast h_step_hyp_30444
  obtain ⟨det_exists_lem_30, h_exists_hyp_20⟩ := he 𝒮 N A B supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨q, z', polynomial_rings_eq_lem_1442, hq, h_step_hyp_25304, hz'⟩ := h_exists_hyp_20 ⟨fun k => (x k.1 k.2).re, by
    rintro ⟨a, ha⟩
    simp only [A, B, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast]
    rw [← core_arithmetic_eq_of_has_deriv_lem_2 a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring⟩
  let U : Submodule ℚ (Matrix m n ℚ) :=
    { carrier := {w | ∀ a ∈ 𝒮, ∑ i, ∑ j, (a i j : ℚ) * w i j = 0}
      add_mem' := by
        intro u v hu core_arithmetic_eq_lem_15176 a ha
        simp [mul_add, Finset.sum_add_distrib, hu a ha, core_arithmetic_eq_lem_15176 a ha]
      zero_mem' := by
        intro a ha
        simp
      smul_mem' := by
        intro c u hu a ha
        have h := hu a ha
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : ℚ) * (c * u i j) = c * ∑ i, ∑ j, (a i j : ℚ) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [h, mul_zero] }
  have h_subset_hyp_160 : ((N : ℤ) + 2) ^ e ≤ ((X : ℤ) + 2) ^ ((s + 4) * e) := by exact_mod_cast hNX
  have h_step_hyp_45452 : OptimalSubvarieties.MatrixLinearNs1724 U ((X + 2) ^ ((s + 4) * e)) := by
    intro w hw
    let φ : (m × n → ℚ) →ₗ[ℚ] Matrix m n ℚ :=
      { toFun := fun y => Matrix.of fun i j => y (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw' : (fun k : m × n => w k.1 k.2) ∈ Submodule.span ℚ
        {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧
          y = fun k => (z k : ℚ)} := by
      apply det_exists_lem_30
      rintro ⟨a, ha⟩
      have h : ∑ i, ∑ j, (a i j : ℚ) * w i j = 0 := hw a ha
      simp only [A, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finset.mul_sum, h,
        mul_zero]
    have hφ : φ (fun k : m × n => w k.1 k.2) = w := by ext i j; rfl
    have h2 := Submodule.mem_map_of_mem (f := φ) hw'
    rw [← Submodule.span_image, hφ] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨y, ⟨z, hzb, h_step_hyp_21172, rfl⟩, rfl⟩
    refine ⟨?_, Matrix.of fun i j => z (i, j), ?_, ?_⟩
    · intro a ha
      have h := h_step_hyp_21172 ⟨a, ha⟩
      simp only [A, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at h
      have h' := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (h_step_hyp_4904 a ha).ne')
      have h'' := congrArg (Int.cast : ℤ → ℚ) h'
      push_cast at h''
      exact h''
    · intro i j
      have := hzb (i, j)
      simp only [Matrix.of_apply]
      push_cast
      exact this.trans h_subset_hyp_160
    · ext i j
      rfl
  refine ⟨q, fun i j => -z' (i, j), U, polynomial_rings_eq_lem_1442, hq.trans hNX, ?_, h_step_hyp_45452, fun w => Iff.rfl, ?_, ?_⟩
  · intro i j
    rw [abs_neg]
    exact (h_step_hyp_25304 (i, j)).trans h_subset_hyp_160
  · intro a ha
    have h1 := h_step_hyp_30520 a ha
    have h2 := congrArg (Int.cast : ℤ → ℂ) (hz' ⟨a, ha⟩)
    simp only [A, B, Fintype.sum_prod_type] at h2
    push_cast at h2
    have hE : (E a ha : ℂ) ≠ 0 := by exact_mod_cast (h_step_hyp_4904 a ha).ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_1442.ne'
    set S1 := ∑ i, ∑ j, (a i j : ℂ) * x i j with hS1
    set CoreArithmeticNs2740 := ∑ i, ∑ j, (a i j : ℂ) * (z' (i, j) : ℂ) with hS2
    have h2' : (E a ha : ℂ) * CoreArithmeticNs2740 = q * Z a ha := by
      rw [← h2, hS2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsplit : ∑ i, ∑ j, (a i j : ℂ) * (x i j + ((-z' (i, j) : ℤ) : ℂ) / (q : ℂ)) = S1 - CoreArithmeticNs2740 / q := by
      rw [hS1, hS2, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit]
    have key : (E a ha : ℂ) * (S1 - CoreArithmeticNs2740 / q) = 0 := by
      rw [mul_sub, ← mul_div_assoc, h1, h2']
      field_simp
      ring
    exact (mul_eq_zero.mp key).resolve_left hE
  · intro K _ _ w
    constructor
    · intro hw a ha
      refine Submodule.span_induction (p := fun w _ => ∑ i, ∑ j, (a i j : K) * w i j = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        have h : ∑ i, ∑ j, (a i j : ℚ) * u i j = 0 := hu a ha
        have h' := congrArg (Rat.cast : ℚ → K) h
        push_cast at h'
        simpa [Matrix.map_apply] using h'
      · simp
      · intro u v _ _ hu core_arithmetic_eq_lem_15176
        simp [mul_add, Finset.sum_add_distrib, hu, core_arithmetic_eq_lem_15176]
      · intro c u _ hu
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : K) * (c * u i j) = c * ∑ i, ∑ j, (a i j : K) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [hu, mul_zero]
    · intro hw
      classical
      let b := Module.Basis.ofVectorSpace ℚ K
      let T : Finset (Module.Basis.ofVectorSpaceIndex ℚ K) :=
        Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (b.repr (w i j)).support
      have hrep : ∀ i j, w i j = ∑ l ∈ T, b l * ((b.repr (w i j) l : ℚ) : K) := by
        intro i j
        have hsub : (b.repr (w i j)).support ⊆ T := by
          intro l hl
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩⟩
        conv_lhs => rw [← b.linearCombination_repr (w i j)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun l (c : ℚ) => c • b l) (fun l _ => zero_smul ℚ _)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Rat.smul_def, mul_comm]
      let v : Module.Basis.ofVectorSpaceIndex ℚ K → Matrix m n ℚ := fun l => Matrix.of fun i j => b.repr (w i j) l
      have core_arithmetic_eq_lem_15176 : ∀ l, v l ∈ U := by
        intro l a ha
        have h0 : ∑ i, ∑ j, (a i j : ℚ) • w i j = 0 := by
          rw [← hw a ha]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.smul_def]
          push_cast
          rfl
        have h1 := congrArg (fun y => b.repr y l) h0
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
          map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
        simpa [v] using h1
      have core_arithmetic_exists_lem_718 : w = ∑ l ∈ T, b l • (v l).map (Rat.cast : ℚ → K) := by
        ext i j
        rw [hrep i j, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [v]
      rw [core_arithmetic_exists_lem_718]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v l, core_arithmetic_eq_lem_15176 l, rfl⟩)
end OptimalSubvarieties.MatrixLinearNs2404
end
section
namespace OptimalSubvarieties.MatrixLinearNs1906
open Matrix OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs2298 MatrixLinearNs2372
theorem matrix_linear_eq_lem_6482 (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (hA : OptimalSubvarieties.MatrixLinearNs748.SubmoduleMatrixCardStruct6) : OptimalSubvarieties.MatrixLinearNs748.IsSubmoduleAbsExistsPred74 := by
  intro g r m R₀ hB₀ β β' h_le_hyp_1686
  obtain ⟨c, h_le_hyp_11092, hc⟩ := hA (artinGaloisDef_1040 g) (Fin r) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_11092
  refine ⟨(m * r + 3 + 2 + m) * c, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), fun τ hτ v ψ D X core_arithmetic_eq_lem_15176 hψ hE hR => ?_⟩
  clear β β' h_le_hyp_11092 h_le_hyp_1686 hB₀
  have core_arithmetic_eq_of_has_deriv_lem_2 := fun b => prod_eq_lem_162 ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR core_arithmetic_eq_of_has_deriv_lem_2
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : artinGaloisDef_1040 g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, witt_subspace_eq_lem_336, matrix_linear_mem_lem_1776, PolynomialRingsNs994, PolynomialRingsNs2000, PolynomialRingsNs1746, ArtinGaloisNs1026⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrixDef_562 ψ D b i} (matrixMatrixDef_14 v) (fun i j => (core_arithmetic_eq_lem_15176 i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨mvpoly_poly_eq_lem_1986, e, a, e0, e1, e2⟩ := hb
      have matrix_linear_eq_lem_9940 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (abs_le_lem_1390 ψ D b i (fun p => by exact_mod_cast mvpoly_poly_eq_lem_1986 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrixDef_562 ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [sum_eq_of_matrix_lem_254, core_arithmetic_eq_of_has_deriv_lem_2, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [matrixMatrixDef_14, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (combinatorics_graph_le_lem_3168 _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, matrixDef_24 ψ D b w i = 0 := fun w => (PolynomialRingsNs2000 w).trans
    ⟨fun h b hb i => (sum_eq_of_matrix_lem_254 ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (sum_eq_of_matrix_lem_254 ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, witt_subspace_eq_lem_336.trans hb, fun i j => (matrix_linear_mem_lem_1776 i j).trans (by exact_mod_cast hb), matrix_linear_eq_of_matrix_lem_1150 PolynomialRingsNs994 hb, fun a ha w hw => ?_,
    (ArtinGaloisNs1026 ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.1 (Set.range fun l => combinatoricsGraphDef_32 (ψ l))
    have h3 := (h1 a).1 (((core_arithmetic_le_lem_2090 g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -artinGaloisDef_132 τ * toR (combinatoricsGraphDef_32 (ψ l)) = toR (combinatoricsGraphDef_32 (ψ l)) * -artinGaloisDef_132 τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [sum_eq_of_matrix_lem_52 ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := PolynomialRingsNs1746 a ha
    have h2 : ∀ i j, (v + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q z)) i j = v i j + z i j / q := fun i j => by
      simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222, div_eq_inv_mul]
    simp only [matrixMatrixDef_14, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, MatrixLinearNs996, n, hn⟩ := combinatorics_graph_eq_lem_3490 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := combinatorics_graph_eq_lem_3490 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (core_arithmetic_eq_of_has_deriv_lem_2 n i).symm.trans (sum_prod_eq_of_matrix_lem_16 ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, matrixDef_24 ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [matrixDef_24]
      | add _ _ _ _ p p' => rw [combinatorics_graph_eq_of_matrix_lem_52, p, p', add_zero]
      | smul _ _ _ p => rw [combinatorics_graph_eq_of_matrix_lem_86, p, mul_zero]
    have h3 := h2 _ hs
    rw [combinatorics_graph_eq_of_matrix_lem_86, sum_prod_eq_of_matrix_lem_16 ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 MatrixLinearNs996.ne') (Nat.cast_ne_zero.2 P0))
end OptimalSubvarieties.MatrixLinearNs1906
end
section
namespace OptimalSubvarieties.MatrixLinearNs2298
open Matrix OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs748 MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (PolynomialRingsNs2078)
theorem matrix_linear_eq_lem_11496 (hA : OptimalSubvarieties.MatrixLinearNs748.SubmoduleMatrixCardStruct6) : OptimalSubvarieties.MatrixLinearNs748.IsSubmoduleAbsExistsPred14 := by
  intro g r R₀ hB₀ β β'
  obtain ⟨coreArithmeticDef_2748, h_le_hyp_11092, h_step_hyp_61688⟩ := hA (Fin r) (Fin r) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_11092
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (artinGaloisDef_1040 g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * coreArithmeticDef_2748) * coreArithmeticDef_2748 + k₁ * coreArithmeticDef_2748 := ⟨_, rfl⟩
  refine ⟨c, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hB₀ (by rw [hc, hk₁, hm₀]; repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)), ?_⟩
  clear β β' h_le_hyp_11092 hB₀
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_le_hyp_3264 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = matrixLinearDef_748 B B') ∨
      ∃ i j, a = sum_eq_lem_62 i j}
  have h_eq_hyp_2056 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have matrix_eq_zero_lem_168 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := matrix_abs_le_lem_28
      have h1 := abelian_heights_le_lem_520 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (abelian_heights_le_lem_520 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) matrix_eq_zero_lem_168) hB i j
      have h2 := abelian_heights_le_lem_520 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (abelian_heights_le_lem_520 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) matrix_eq_zero_lem_168) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, matrixLinearDef_748, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact matrix_abs_le_lem i' j' i j (by exact_mod_cast h_le_hyp_3264)
  obtain ⟨-, -, W, -, -, -, h_step_hyp_36294, hW, -, -⟩ := h_step_hyp_61688 X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_eq_hyp_2056 a ha, 1, 0, one_pos, h_le_hyp_3264, by simp⟩
  have h_step_hyp_36826 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → ConvexMeasureNs724 χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (sum_eq_lem_62 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_eq_of_matrix_lem_220] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * matrixLinearDef_962 w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← matrix_linear_eq_lem_1156, matrix_eq_lem_1348 _ hsym]
      have h := hχ' (matrixLinearDef_748 B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => submodule_eq_zero_of_matrix_lem _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, h_mem_hyp_2074⟩ := lin_indep_exists_lem W h_step_hyp_36294
  have h_step_hyp_14852 : ∀ l, (χ l).IsSymm := fun l => (h_step_hyp_36826 _ (hχ l).1).1
  have h_le_hyp_14646 : (X₁ + 2) ^ coreArithmeticDef_2748 ≤ (X + 2) ^ (k₁ * coreArithmeticDef_2748) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ coreArithmeticDef_2748
    rw [hX₁, hk₁]; exact artin_galois_prop_lem_222 m₀ X
  refine ⟨χ, fun l => ⟨h_step_hyp_36826 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ coreArithmeticDef_2748 ≤ (X + 2) ^ c :=
      h_le_hyp_14646.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ coreArithmeticDef_2748 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_le_hyp_15186 hs hXY hsY core_arithmetic_eq_lem_21646
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ coreArithmeticDef_2748 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_le_hyp_7882 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_le_hyp_6680 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = sum_eq_lem_62 i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := abs_sum_le_of_matrix_lem_16 b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact matrix_abs_le_lem i' j' i j (by exact_mod_cast h_le_hyp_7882)
  have h_sum_hyp_216 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, h_ideal_eq_hyp_48, h_dvd_hyp_70⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_le_hyp_10008 : e ≤ Y := by exact_mod_cast h_ideal_eq_hyp_48
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_le_hyp_10008 h_le_hyp_15186
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_dvd_hyp_70 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [sum_mem_lem_1858, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [matrix_eq_lem_1348 _ (h_step_hyp_14852 l)]
        ring
    · exact ⟨1, 0, one_pos, h_le_hyp_7882, by rw [sum_eq_of_matrix_lem_220, matrix_sum_eq_lem_12 hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_step_hyp_37308, hL, log_height_finrank_log_le_lem_8, hK⟩ := h_step_hyp_61688 X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_le_hyp_6680)) (fun A hA => ⟨hS A hA, h_sum_hyp_216 A hA⟩)
  have h_le_hyp_1354 : (X₂ + 2) ^ coreArithmeticDef_2748 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_ideal_eq_hyp_24 : N₁ ≤ (Y + 2) ^ (k₁ * coreArithmeticDef_2748) := by
      rw [hN₁]; exact h_le_hyp_14646.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * coreArithmeticDef_2748) := by
      rw [pow_add, hX₂]
      exact (matrix_linear_le_lem_1514 (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_ideal_eq_hyp_24)
    calc (X₂ + 2) ^ coreArithmeticDef_2748 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * coreArithmeticDef_2748)) ^ coreArithmeticDef_2748 := Nat.pow_le_pow_left h1 coreArithmeticDef_2748
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * coreArithmeticDef_2748) * coreArithmeticDef_2748) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have polynomial_rings_eq_lem_1442 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_step_hyp_63042 : ∀ i j, z j i = z i j := by
    intro i j
    have h := log_height_finrank_log_le_lem_8 (sum_eq_lem_62 i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_eq_of_matrix_lem_220 (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [matrix_sum_eq_lem_12 hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' polynomial_rings_eq_lem_1442] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_le_hyp_1354, fun i j => (hzb i j).trans (by exact_mod_cast h_le_hyp_1354),
    matrix_linear_eq_of_matrix_lem_1150 h_step_hyp_37308 h_le_hyp_1354, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [matrixMatrixDef_222, Matrix.smul_apply, Matrix.map_apply, h_step_hyp_63042 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (sum_eq_lem_62 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_eq_of_matrix_lem_220] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [sum_mem_lem_1858]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← matrix_eq_lem_1348 _ (h_step_hyp_14852 l), (h_step_hyp_36826 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_eq_of_matrix_lem_220, matrix_sum_eq_lem_12 (matrix_card_abs_le_lem_8 w w') i j, sub_self]
  · have artinGaloisDef_934 : ∀ i j, (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, matrixMatrixDef_222, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [artinGaloisDef_934]
    exact log_height_finrank_log_le_lem_8 a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← matrix_linear_eq_lem_1156, matrix_eq_lem_1348 _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_eq_of_matrix_lem_220]; simp only [Matrix.map_apply]; rw [matrix_sum_eq_lem_12 hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h_mem_hyp_2074 hW')
    obtain ⟨N, hN, m, hm⟩ := core_arithmetic_exists_lem_770 t
    have h_sum_hyp_340 : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_step_hyp_1538 : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h_sum_hyp_340 i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => matrix_eq_lem_1348 _ (h_step_hyp_14852 l) s
      simp only [e1]
      rw [← sum_mem_lem_1858 m χ s, ← hβ, matrix_eq_lem_1348 _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_step_hyp_1538 ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := core_arithmetic_eq_lem_21646 m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, h_ideal_eq_hyp_48, h_dvd_hyp_70⟩ := hx
          rw [← sum_mem_lem_1858 x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, h_ideal_eq_hyp_48, h_dvd_hyp_70⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← sum_mem_lem_1858 m χ S'] at hz
    simp only [h_step_hyp_1538 ℚ] at hz
    rw [matrix_eq_lem_1348 _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
end OptimalSubvarieties.MatrixLinearNs2298
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix MatrixLinearNs2372
theorem submodule_matrix_exists_of_card_lem_2 (matrix_linear_eq_lem_11546 : MatrixLinearNs1698.SubmoduleCardAbsStruct2) (κ : Type) [Fintype κ] (k : ℕ) {R₀ : ℕ} (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (β : Fintype.card κ ≤ R₀) (β' : k ≤ R₀) : ∃ c, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧ ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), MatrixLinearNs1146 X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, h_le_hyp_11092, he⟩ := matrix_linear_eq_lem_11546 κ R₀ hB₀ β
  refine ⟨(k + 2) * e, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), fun ε X A hA x hx => ?_⟩
  clear β β' h_le_hyp_11092 hB₀
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have core_arithmetic_eq_lem_23628 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
theorem submodule_abs_exists_lem_30 (matrix_linear_eq_lem_11546 : MatrixLinearNs1698.SubmoduleCardAbsStruct2) (g r : ℕ) {R₀ : ℕ} (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (h_ne_zero_hyp_1158 : g ≤ R₀) (β' : r ≤ R₀) : ∃ c, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧ ∀ (𝔩 : Submodule ℚ (AbelianHeightsNs14 g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (X : ℕ),
    MatrixLinearNs1724 𝔩 X → MatrixLinearNs1724 U X → ∀ a ∈ 𝔩, PolynomialRingsNs660 a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ PolynomialRingsNs660 a ∧ ∀ w ∈ U, a * w ∈ U) ∧ MatrixLinearNs1146 X c a} := by
  obtain ⟨c, h_le_hyp_11092, hc⟩ := submodule_matrix_exists_of_card_lem_2 matrix_linear_eq_lem_11546 (Fin (Module.finrank ℚ (AbelianHeightsNs14 g ℚ)) ⊕
    Fin (Module.finrank ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) × Fin (Module.finrank ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ))) (Fintype.card (artinGaloisDef_1040 g) + 3) (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_11092
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (AbelianHeightsNs14 g ℚ))) + (c + 1), (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  clear h_ne_zero_hyp_1158 β' h_le_hyp_11092 hB₀
  obtain ⟨β, hβ, hβ'⟩ := sum_eq_of_finrank_submodule_lem_2 h1
  obtain ⟨ω, hω, h_step_hyp_25444⟩ := sum_eq_of_finrank_submodule_lem_2 h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_step_hyp_25444 _ (h4 _ (hω j).1)
  have hA := sum_iff_lem_94 β ω
  refine submodule_mem_lem_84 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (core_arithmetic_exists_lem_302 β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, core_arithmetic_eq_lem_23628⟩
    obtain ⟨h7, h_dvd_hyp_98⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, MatrixLinearNs1146.core_arithmetic_prop_lem_8 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_step_hyp_25444 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h_dvd_hyp_98]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_eq_hyp_32, e⟩ := core_arithmetic_eq_lem_23628 (.inl i)
      exact e ▸ MatrixLinearNs1146.smul h_eq_hyp_32 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1146.J g)).add ((MatrixLinearNs1146.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact MatrixLinearNs1146.mvpoly_poly_eq_lem_20 p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.mvpoly_poly_eq_lem_14.mono (by omega) _ _, MatrixLinearNs1146.mvpoly_poly_eq_lem_20 p q]
theorem matrix_linear_eq_lem_6304 (matrix_linear_eq_lem_11546 : MatrixLinearNs1698.SubmoduleCardAbsStruct2) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) : IsSubmoduleAbsIffPred10 := by
  intro g r R₀ hB₀ β β'
  obtain ⟨c, h_le_hyp_11092, hc⟩ := submodule_abs_exists_lem_30 matrix_linear_eq_lem_11546 g r hB₀ β β'
  refine ⟨Fintype.card (artinGaloisDef_1040 (g + r)) + (Fintype.card (artinGaloisDef_1040 (g + r)) + (2 * Fintype.card (artinGaloisDef_1040 g) + 7 + (Fintype.card (artinGaloisDef_1040 g) + c + 1)) +
    (2 * Fintype.card (artinGaloisDef_1040 g) + 7)), (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 _ h A hA => ?_⟩
  clear β β' h_le_hyp_11092 hB₀
  have g1 := MatrixLinearNs1146.combinatorics_graph_eq_lem_20 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100
  have g2 := MatrixLinearNs1146.combinatorics_graph_eq_lem_20 (v := -v₀) (s := -s₀) h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 (by simpa using h_eq_hyp_32) (by simpa using h_step_hyp_48100)
  have e1 : combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀) * combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q (-v₀)) (matrixMatrixDef_222 q' (-s₀)) = 1 := by
    rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((log_sum_prod_exists_lem g r).1 ℚ).2.1]
    simp [matrix_linear_eq_of_matrix_lem_990, matrixLinearDef_962]
  rw [inv_eq_right_inv e1] at h
  generalize combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀) = G at *
  generalize combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q (-v₀)) (matrixMatrixDef_222 q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (AbelianHeightsNs14 (g + r) ℚ)) = W
  clear h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 matrix_linear_eq_lem_11546 log_sum_prod_exists_lem
  have lin : ∀ (t t' u : ℚ) a a' (v v' : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S S', G' * linearRecurrenceDef t a v S * G + u • (G' * linearRecurrenceDef t' a' v' S' * G) =
      G' * linearRecurrenceDef (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : AbelianHeightsNs14 g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ PolynomialRingsNs660 a ∧ ∀ w ∈ U, a * w ∈ U) → MatrixLinearNs1146 X c a → MatrixLinearNs1146 X 1 v →
      MatrixLinearNs1146 X 1 S → G' * linearRecurrenceDef (t : ℚ) a v S * G ∈ W := fun t a v core_arithmetic_eq_lem_15176 S hS ht ha mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => by
    have polynomial_rings_exists_lem_690 : MatrixLinearNs1146 X (Fintype.card (artinGaloisDef_1040 g) + c + 1) ((1 : ℚ) • linearRecurrenceDef (t : ℚ) a v S) := by
      refine MatrixLinearNs1146.core_arithmetic_eq_lem_17920 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [mvpoly_poly_eq_lem_1986.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), polynomial_rings_eq_lem_4406.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (polynomial_rings_eq_lem_4406.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1146.J g)).mvpoly_poly_eq_lem_14.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), polynomial_rings_eq_lem_3516.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (MatrixLinearNs1146.smul (a := 0) ht MatrixLinearNs1146.mvpoly_poly_eq_lem).mvpoly_poly_eq_lem_14.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (MatrixLinearNs1146.smul (a := 0) ht MatrixLinearNs1146.mvpoly_poly_eq_lem).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B core_arithmetic_le_lem_4402 val_fld_2500 using (g2.mul polynomial_rings_exists_lem_690).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at val_fld_2500
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, core_arithmetic_eq_lem_15176, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast core_arithmetic_le_lem_4402 i j, Matrix.ext val_fld_2500⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : AbelianHeightsNs14 g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℚ) ∧ ∀ w ∈ U, (0 : AbelianHeightsNs14 g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [PolynomialRingsNs660], fun w _ => by simp⟩
  obtain ⟨t, a, v, core_arithmetic_eq_lem_15176, S, hS, e, p1, ⟨b, hb, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := (h A).1 hA
  have abelianHeightsDef_260 := submodule_mem_lem_84 W (fun a => G' * linearRecurrenceDef 0 a (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 core_arithmetic_ne_zero_lem_70)
  have complexAnalyticDef_38 := submodule_mem_lem_84 W (fun v => G' * linearRecurrenceDef 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 (MatrixLinearNs1146.int hB) MatrixLinearNs1146.mvpoly_poly_eq_lem_20) v (h3 core_arithmetic_eq_lem_15176)
  have complexAnalyticDef_128 := submodule_mem_lem_84 W (fun S => G' * linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 (MatrixLinearNs1146.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem abelianHeightsDef_260 (W.smul_mem 1 complexAnalyticDef_38)) (W.smul_mem 1 complexAnalyticDef_128))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this
end OptimalSubvarieties.MatrixLinearNs748
end
