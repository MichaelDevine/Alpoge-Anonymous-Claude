import Proofs.WittSubspace.Bounded2MatrixIffPrimePart2
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)

namespace WittSubspaceNs1018
theorem witt_subspace_exists_of_log_prime_lem {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem coprime_prop_of_padic_val_prime_lem {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem witt_subspace_exists_of_inj_lem {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    coreArithmeticDef_556 (fun α => if ∃ β, bot β = α then t else 1) (coreArithmeticDef_198 top bot (fun _ => t * N) w) =
      coreArithmeticDef_198 top bot (fun _ => N) (coreArithmeticDef_556 (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [coreArithmeticDef_556, coreArithmeticDef_198, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}
theorem matrix_linear_le_lem_2140 (h : L.WittSubspaceNs36) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + logDef_84 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ logDef_84 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := CombinatoricsGraphNs724.matrix_linear_le_lem_2140 h
  obtain ⟨polynomial_rings_eq_lem_3886, -, h_le_hyp_14038, -⟩ := CoreArithmeticNs2100.matrix_linear_le_lem_2140 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, h_le_hyp_14828⟩ := un.range
  have h_eq_hyp_6052 := un.coreArithmeticDef_1400.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, coreArithmeticDef_2634, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, AbelianHeightsNs490, h_norm_le_hyp_56⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have PolynomialRingsNs994 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ PolynomialRingsNs994 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ PolynomialRingsNs994
  have sum_eq_lem_1224 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) sum_eq_lem_1224
  have h_step_hyp_18308 : (1 : ℝ) ≤ L.ρ := matrix_linear_mem_of_mvpoly_poly_lem_134.trans (Nat.le_ceil _)
  have matrix_linear_eq_zero_lem_828 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have MatrixLinearNs2180 := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [CoreArithmeticGeneratorsNs.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans sum_eq_lem_1224) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans sum_eq_lem_1224)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) sum_eq_lem_1224, one 3]
  · have h_le_hyp_4760 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast polynomial_rings_eq_lem_3886
    have h_le_hyp_4072 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.CombinatoricsGraphNs470 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         PolynomialRingsNs994 (by norm_num)) (by positivity)).trans h_le_hyp_4760
    have ArtinGaloisNs1956 : (1 : ℝ) ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast L.S.one_le
    have MatrixLinearNs766 : 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 := by positivity
    have IsComplexAnalyticEqPred252 : L.J ≤ L.top := by
      rw [CoreArithmeticGeneratorsNs.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le PolynomialRingsNs994 (one_le_pow₀ sum_eq_lem_1224))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 2 by
        linarith [le_self_pow₀ ArtinGaloisNs1956 two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_le_hyp_4072 c0) (by positivity))).trans_eq (by ring)
    have t₂ : logDef_84 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ)    ^ 3)) := by
      rw [logDef_84]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left h_le_hyp_4760
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_le_hyp_4760 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have coreArithmeticDef_1400 : 12 * L.S.AbelianHeightsNs490 ≤ L.S.coreArithmeticDef_1400 := by
      have CoreArithmeticNs646 : 0 ≤ L.S.AbelianHeightsNs490 := le_trans (by positivity) AbelianHeightsNs490
      rw [CoreArithmeticNs106.coreArithmeticDef_1400, le_div_iff₀ L.S.val_fld_6058, CoreArithmeticNs106.coreArithmeticDef_2634]
      linarith [mul_le_of_le_one_right CoreArithmeticNs646 h_norm_le_hyp_56, show 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w MatrixLinearNs766 (show 0 < 60 by norm_num), w MatrixLinearNs766 (show 26 < 60 by norm_num),
        w MatrixLinearNs2180 (show 0 < 50 by norm_num),
      w MatrixLinearNs2180 (show 6 < 50 by norm_num), w MatrixLinearNs2180 (show 26 < 50 by norm_num),
          w MatrixLinearNs2180 (show 32 < 50 by norm_num)]
  · rw [logDef_84]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) h_step_hyp_18308)))
end WittSubspaceNs1018
open WittSubspaceNs1018

theorem witt_subspace_exists_lem_88 : IsCoreArithmeticEqPred2992 := by
  intro convexMeasureDef_102 house move core_arithmetic_prop_lem_420 metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c val_fld_160 exp_eventually_lem_18 h_le_hyp_6934
    scheme_eq_lem_200 obj rep convex_measure_prop_lem_1110 hY h_step_hyp_22804 ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, CombinatoricsGraphNs724.CoreArithmeticNs2644 L K k := ⟨_, _, CombinatoricsGraphNs724.matrix_linear_le_lem_2140 hN⟩
  obtain ⟨polynomial_rings_eq_lem_3886, AbelianHeightsNs490, h_le_hyp_14038, -⟩ := CoreArithmeticNs2100.matrix_linear_le_lem_2140 hN
  obtain ⟨space, root, one, total, matrix_linear_le_lem_536⟩ := matrix_linear_le_lem_2140 hN
  obtain ⟨𝒬, val_fld_2712, many⟩ := hN.aux
  have M := convexMeasureDef_102 L.S
  obtain ⟨h0, -, hT, -, -, -, -, PolynomialRingsNs736⟩ := un.height
  obtain ⟨-, -, -, x1, h_le_hyp_14828⟩ := un.range
  have h_eq_hyp_6052 := un.coreArithmeticDef_1400.2.2.1
  have h_eq_hyp_8246 := hN.normDef_24.1
  have h_eq_hyp_8616 := un.schemes_curves_prop_lem_482.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.combinatorics_graph_le_lem_2790.1
  have h_le_hyp_14670 : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_6934) (by linarith)
  have val_fld_852 : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_6934) (by linarith)
  have lin_indep_exists_lem : L.S.ConvexMeasureNs1988 Z (95 * L.π) := fun P hP =>
      ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).1 L.S exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left exp_eventually_lem_18.card))
      zero_le_two) (Real.exp_pos _).le).trans un.normDef_24).trans (by linarith))⟩
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.convex_measure_exists_lem_334 _ 0, A.convex_measure_eq_lem_1554, NNReal.coe_natCast]
  have IsSumEqZeroPred6 : ∀ a : SchemesCurvesNs400, A.D (a • y) = A.D y := fun a => A.convex_measure_eq_lem_2552 a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      IsPadicValLogPrimeLePred f ((L.U : ℝ) ^ 13 * L.top + logDef_84 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.CoreArithmeticNs16, u = fun α => if ∃ β, bot β = α then (t i : A.CoreArithmeticNs16) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.CoreArithmeticNs16) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_556 u w) (coreArithmeticDef_992 o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 top bot (fun _ => N) (coreArithmeticDef_556 u w)) (coreArithmeticDef_992 o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP exp_eventually_lem_18.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := convex_measure_prop_lem_1110 (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ val_fld_160.1 o₁ o₂
      rw [hu, ← witt_subspace_exists_of_inj_lem scheme_eq_lem_200.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP exp_eventually_lem_18.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (coreArithmeticDef_556 u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ exp_eventually_lem_18.order
      (le_of_add_le_left exp_eventually_lem_18.sum) scheme_eq_lem_200 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : SchemesCurvesNs400), (N : ℝ) ≤ Real.exp Y →
        L.S.MatrixLinearCommNs Z (coreArithmeticDef_198 top bot (fun _ => (N : A.CoreArithmeticNs16)) (coreArithmeticDef_556 u w))
        (coreArithmeticDef_992 o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 N))
            ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨h_step_hyp_60048, h_step_hyp_3470⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have IsMatrixLePred24 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ lin_indep_exists_lem
        ⟨h_step_hyp_60048.1, h_step_hyp_60048.2.1.mono polynomial_rings_eq_lem_3886, h_step_hyp_60048.2.2.trans AbelianHeightsNs490⟩
        ⟨(obj.1.matrix_linear_eq_lem_120 a).smul _, ((CoreArithmeticNs1618.convex_measure_le_lem_210 obj.2.1 a).smul _).mono polynomial_rings_eq_lem_3886, by
          rw [scale, IsSumEqZeroPred6]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans AbelianHeightsNs490⟩ h_step_hyp_3470
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at IsMatrixLePred24
      refine ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ _).1.trans ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ?_)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine IsMatrixLePred24.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small submoduleDef_50 => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => IsSumEqZeroPred6 _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show coreArithmeticDef_198 top bot (fun _ => ((0 : ℕ) : A.CoreArithmeticNs16)) (coreArithmeticDef_556 u w) =
            coreArithmeticDef_556 u w by
          funext α l; simp [coreArithmeticDef_198]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans submoduleDef_50)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.CoreArithmeticNs16)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f sums sum_ne_zero_of_abs_lem using steps
  have ArtinGaloisNs1332 : 0 < L.U ^ 6 := pow_pos (by have := hN.combinatorics_graph_le_lem_2790.1; omega) 6
  have h_eq_hyp_9416 := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos ArtinGaloisNs1332 (by have := un.weight.2.2.2; omega)) h_eq_hyp_9416 obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ ArtinGaloisNs1332))).1
  have d1 := A.finrank_le_lem_336
  obtain ⟨q, hq, small⟩ := witt_subspace_exists_of_log_prime_lem (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.suppSumDef q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sums i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have MatrixLinearNs2180 := h0.trans hT
        linarith [A.convex_measure_eq_zero_lem_348 (h_eq_hyp_9416.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast h_step_hyp_22804)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + logDef_84 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (padic_val_has_sum_log_eq_lem (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left h_le_hyp_14038 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sums i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (val_fld_2712 q hq).1, (val_fld_2712 q hq).2, coprime_prop_of_padic_val_prime_lem sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    sum_ne_zero_of_abs_lem i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sums i).1 q)
                                          (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.mvpoly_poly_coeff_ne_zero_lem q).b ((m : ℝ≥0) • y') ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) - tensorLiouvilleDef_126 ((m : ℝ≥0) • y).matrix_linear_eq_lem_3254
      ((m : ℝ≥0) • y').matrix_linear_eq_lem_3254 ≤ _ :=
    L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 ArtinGaloisNs1332
  rw [← FilteredRingGrading.convex_measure_eq_lem_2798 ((m : ℝ≥0) • y'), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024, FilteredRingGrading.convex_measure_eq_lem_2798, FilteredRingGrading.abs_eq_lem_792,
      FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : norm_integral_eq_of_measurable_lem y'.matrix_linear_eq_lem_3254 ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2080

theorem core_arithmetic_le_of_prime_lem_60 {A : ConvexMeasureReductionNs} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • x)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1214 x y) (Nat.cast_nonneg m)

theorem core_arithmetic_eq_lem_21666 {A : ConvexMeasureReductionNs} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast]

theorem core_arithmetic_le_lem_3558 {A : ConvexMeasureReductionNs} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [core_arithmetic_eq_lem_21666 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul schemes_curves_mem_lem_272 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem submodule_le_of_witt_mvpoly_lem {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.coreArithmeticDef_1504 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.core_arithmetic_le_lem_702 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_eq_lem_318.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) hK.card_eq_lem_318.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have core_arithmetic_eq_lem_23628 := hK.card_eq_lem_318.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end CoreArithmeticNs2080

open CoreArithmeticNs2080 in
theorem core_arithmetic_eq_lem_7390 : IsCoreArithmeticEqPred2618 := by
  intro val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834 val_fld_1136 A n K hK σ _ _ _ Z z α γ a y hc
    h_eq_hyp_6500 hcard coeff_ne_zero_of_val_lem h_step_hyp_50916 val_fld_2332 h_tendsto_hyp_20 hrp artin_galois_eq_lem_4524
  have hM := val_fld_2900 K.S
  have artin_galois_le_lem_3434 := (val_fld_6054 K).1 σ
  have prod_prop_lem := (val_fld_4644 K hK).2 Z z hc hcard
  have hL := val_fld_5506 K hK Z (K.polynomial_rings_eq_lem_4394 σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_step_hyp_40958, -, -⟩ := core_arithmetic_eq_lem_19088 (F := A.F) 0 0
  have schemes_curves_mem_lem_272 : 1 ≤ K.k := le_trans (hK.core_arithmetic_le_lem_702 122) hK.nodes.1
  have core_arithmetic_eq_lem_1694 : 2 ≤ K.k := by
    have := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_le_hyp_14672 : (0 : ℝ) < K.k := by exact_mod_cast schemes_curves_mem_lem_272
  have he1 : 1 ≤ K.coreArithmeticDef_1504 60 := hK.core_arithmetic_le_lem_5704 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.normDef_24.1.le (hK.convex_measure_le_lem_26 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have matrix_linear_le_lem_2438 : K.S.ConvexMeasureNs1988 Z ((10 : ℕ) * K.π) := prod_prop_lem.1 h_eq_hyp_6500 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_lt_hyp_990 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_inj_hyp_286 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_abs_le_hyp_192 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_abs_hyp_56 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.val_fld_6270 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_abs_le_hyp_192 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp K.val_fld_6270 * Real.exp (z γ + K.val_fld_6270) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.val_fld_6270) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 val_fld_2332
  choose g hg using fun v => prod_prop_lem.2.1 α γ (N v) coeff_ne_zero_of_val_lem (h_abs_hyp_56 v)
  obtain ⟨C, h_sum_hyp_26, h_step_hyp_26934⟩ := val_fld_1136 K hK Z (K.polynomial_rings_eq_lem_4394 σ) (K.polynomial_rings_eq_lem_4394 σ) α γ a y N g
    (fun v => artin_galois_eq_lem_548 (coreArithmeticDef_478 α γ (N v))) hloc coeff_ne_zero_of_val_lem artin_galois_eq_lem_4524 h_inj_hyp_286 h_abs_le_hyp_192 h_tendsto_hyp_20 hrp artin_galois_le_lem_3434.frame
    fun v => ⟨le_trans (hg v) hπ, artin_galois_le_lem_3434.add α γ (N v) coeff_ne_zero_of_val_lem h_step_hyp_50916⟩
  obtain ⟨G, h_step_hyp_29896, h_step_hyp_44164⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.step C core_arithmetic_eq_lem_1694 h_lt_hyp_990
  rw [h_sum_hyp_26] at h_step_hyp_29896
  have h_le_hyp_2296 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_eq_lem_318.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) hK.card_eq_lem_318.1)
    exact_mod_cast this
  have h_lt_hyp_2054 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_step_hyp_56812 := hM.of_prime h_step_hyp_29896 h_lt_hyp_2054
  have hX :
      2 * (K.k * A.D y + logDef_84 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_eq_hyp_3386 := hK.core_arithmetic_le_lem_4090
    have h1 : K.k * A.D y + logDef_84 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left h_tendsto_hyp_20.2.2 h_le_hyp_14672.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_step_hyp_39216 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_le_hyp_11598 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.witt_subspace_le_of_submodule_lem_4 (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.coreArithmeticDef_1400.2.2
      have hη := hK.core_arithmetic_le_lem_1700
      have hμ := hK.core_arithmetic_le_lem_5734
      have h_step_hyp_48476 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_le_hyp_11598
      nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_39216 h_eq_hyp_3386.le]
    rw [div_le_iff₀ h_lt_hyp_2054, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_le_hyp_3308 : (1 : ℝ) ≤ K.k := by exact_mod_cast schemes_curves_mem_lem_272
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.core_arithmetic_le_lem_5734 h_le_hyp_3308
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_step_hyp_56812 hX fun P _ hP m hm h_card_le_hyp_190 => ?_
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have diff_on_diff_exists_lem_8 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg polynomial_rings_eq_lem_774.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_abs_hyp_68 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prod_prop_lem.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) coeff_ne_zero_of_val_lem h_abs_hyp_68
  refine ⟨g', hg', ?_⟩
  have hy : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.coreArithmeticDef_1504 60) 100 1 :=
    hL.card_eq_lem_318 a y (K.coreArithmeticDef_1504 60) 100 h_tendsto_hyp_20 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.CoreArithmeticNs16) ≠ (N v : A.CoreArithmeticNs16) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [h_lt_hyp_990 v]
  have h_step_hyp_2940 : logHeightFinrankDef_2 (0 : A.CoreArithmeticNs16) ≤ 3 * K.J := by
    have := h_step_hyp_40958 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.core_arithmetic_le_lem_4924]
  have h0 := h_step_hyp_26934 0 h_step_hyp_2940 (by simpa using hsN 0 le_rfl)
  have h_ne_zero_hyp_1144 :
      coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.CoreArithmeticNs16)) (K.polynomial_rings_eq_lem_4394 σ) = K.polynomial_rings_eq_lem_4394 σ := by
    funext β l
    simp [coreArithmeticDef_198]
  rw [h_ne_zero_hyp_1144] at h0
  have d0 := val_fld_2834 K hK Z _ _ _ _ _ _ _ 100 99 1 2 matrix_linear_le_lem_2438 hy h0 (by norm_num) (by norm_num) hcc
  have PolynomialRingsNs498 : dist y ((K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 0) ≤ 4 * K.coreArithmeticDef_1504 60 := by
    refine core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_step_hyp_22282 : logHeightFinrankDef_2 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoreArithmeticNs16) ≤ 3 * K.J := by
    have := h_step_hyp_40958 _ _ diff_on_diff_exists_lem_8 hu.le
    linarith [hK.core_arithmetic_le_lem_4924]
  have hU := h_step_hyp_26934 _ h_step_hyp_22282 (hsN _ (by positivity))
  have hgy := hL.carry Z (artin_galois_eq_lem_548 (coreArithmeticDef_478 α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (artin_galois_le_lem_3434.add α γ _ coeff_ne_zero_of_val_lem h_step_hyp_50916) hy
  have d1 := val_fld_2834 K hK Z _ _ _ _ _ _ _ 99 99 1 2 matrix_linear_le_lem_2438 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoreArithmeticNs16)) ≤ 4 * K.coreArithmeticDef_1504 60 := by
    refine core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_eq_hyp_2426 : g' • (A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • y) = (A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.convex_measure_eq_lem_3856 P.1 g' ((m : ℝ≥0) • y) 0 Chain2.o).1]
    exact congrArg _ (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g' _ y)
  have core_arithmetic_exists_lem_630 := (h_step_hyp_44164 P.1 m).trans (submodule_le_of_witt_mvpoly_lem hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoreArithmeticNs16) = ((P.1 : ℕ) : A.CoreArithmeticNs16) ^ m := by push_cast; rfl
  have e1 := (core_arithmetic_le_of_prime_lem_60 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have matrix_linear_eq_lem_9940 := (core_arithmetic_le_of_prime_lem_60 P.1 m y _).trans (mul_le_mul_of_nonneg_left PolynomialRingsNs498 (Nat.cast_nonneg m))
  rw [dist_comm] at matrix_linear_eq_lem_9940 core_arithmetic_exists_lem_630
  rw [hcast] at e1
  have h_lt_hyp_1430 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_step_hyp_3144 : 0 ≤ (m : ℝ) * K.coreArithmeticDef_1504 60 := mul_nonneg (Nat.cast_nonneg m) (hK.convex_measure_lt_lem_126 60).le
  rw [h_eq_hyp_2426]
  calc _ ≤ _ := dist_triangle4 _
        ((A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 (((P.1 : ℕ) : A.CoreArithmeticNs16) ^ m)))
        ((A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 0)) _
    _ ≤ m * (4 * K.coreArithmeticDef_1504 60) + m * K.coreArithmeticDef_1504 60 + m * (4 * K.coreArithmeticDef_1504 60) := add_le_add (add_le_add e1 core_arithmetic_exists_lem_630) matrix_linear_eq_lem_9940
    _ ≤ m * K.coreArithmeticDef_1504 59 := by linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
