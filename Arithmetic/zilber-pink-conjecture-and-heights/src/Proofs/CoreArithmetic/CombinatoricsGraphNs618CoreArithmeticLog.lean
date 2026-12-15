module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeZmod8
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod108
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
namespace CombinatoricsGraphNs230
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem core_arithmetic_prop_of_log_prime_lem_10 (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {N matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]
    (Ω : σ → ℕ) (h_dvd_hyp_168 : ∀ α, Ω α ∣ matrix_linear_exists_lem_1364) (h_step_hyp_14296 : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (h_le_hyp_7246 : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (h_log_le_hyp_174 : Real.log matrix_linear_exists_lem_1364 ≤ z) (h_eq_hyp_6356 : z ≤ T)
    (PolynomialRingsNs2010 : σ × Fin N → towerBound → ZMod matrix_linear_exists_lem_1364) (h_step_hyp_33098 : MatrixLinearNs1134 fun ω k => PolynomialRingsNs2010 k ω) (S : σ → (towerBound → ZMod matrix_linear_exists_lem_1364) → w.A.M.F)
    (h_step_hyp_4828 : ∀ α, Eqv (S α)) (h_eq_hyp_8354 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0)
    (hnorm : ∀ α X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, MatrixLinearNs1134 X → ∀ (Δ : Type) [Fintype Δ] (Z : towerBound → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (mvpolyPolyDef_12 X (κ ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (S α X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, MatrixLinearNs1134 X → ∀ (Δ : Type) (Z : towerBound → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ tensorLiouvilleDef_126 (S α X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
    (h_step_hyp_22042 : ∀ α X, MatrixLinearNs1134 X → tensorLiouvilleDef_126 (S α X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (val_fld_2002 : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (h_le_hyp_2948 : ∀ α P, s α P ≤ val_fld_2002 P) (h_le_hyp_4212 : ∀ P, 0 ≤ val_fld_2002 P) :
    zmodDef_96 (artinGaloisDef_996 Ps (fun P => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
             (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
               (fun ω => (((PolynomialRingsNs2010 k ω).val : ZMod (P : ℕ)), (PolynomialRingsNs2010 k ω).val / Ω k.1, (0 : Fin 1)))))
        (core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => S k.1 (PolynomialRingsNs2010 k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1)) -
      2 * zmodDef_96 (artinGaloisDef_996 Ps (fun P => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
            (fun ω => (((PolynomialRingsNs2010 k ω).val : ZMod (P : ℕ)), (PolynomialRingsNs2010 k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ IsCoreArithmeticLePred110 : σ × Fin N, s IsCoreArithmeticLePred110.1 P * Real.log P + val_fld_2002 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => S k.1 (PolynomialRingsNs2010 k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
              (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1)).matrix_linear_eq_lem_3254) ∧
    logSumDef_12 (artinGaloisDef_996 Ps (fun P => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
            (fun ω => (((PolynomialRingsNs2010 k ω).val : ZMod (P : ℕ)), (PolynomialRingsNs2010 k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (val_fld_2002 P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have h_lt_hyp_1728 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, matrix_linear_exists_lem_1364 = Ω k.1 * (matrix_linear_exists_lem_1364 / Ω k.1) := fun k => (Nat.mul_div_cancel' (h_dvd_hyp_168 k.1)).symm
  have abs_sum_le_lem_246 : ∀ k : σ × Fin N, NeZero (matrix_linear_exists_lem_1364 / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos matrix_linear_exists_lem_1364) (h_dvd_hyp_168 k.1)) (h_step_hyp_14296 k.1))⟩
  have h_val_hyp_252 : artinGaloisDef_996 Ps (fun P => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((PolynomialRingsNs2010 k ω).val : ZMod (P : ℕ)), (PolynomialRingsNs2010 k ω).val / Ω k.1, (0 : Fin 1)))) =
      primeZmodDef_8 w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => matrix_linear_exists_lem_1364 / Ω k.1) Ps PolynomialRingsNs2010
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [primeZmodDef_8, coreArithmeticDef_1216]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact zmod_eq_lem_876 _ _ (hqv k) (PolynomialRingsNs2010 k)
  have hlt : ∀ (α : σ) (x : ZMod matrix_linear_exists_lem_1364), x.val / Ω α < matrix_linear_exists_lem_1364 / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (h_dvd_hyp_168 α) (ZMod.val_lt x)
  have h_step_hyp_13104 : ∀ (X : towerBound → ZMod matrix_linear_exists_lem_1364) (α : σ), IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / Ω α) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (matrix_linear_exists_lem_1364 / Ω α) X) := by
    intro X α
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      simp only [zmodZmodDef_194] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [zmodZmodDef_194, h]
  have h_step_hyp_50128 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => zmodZmodDef_194 (Ω k.1) (matrix_linear_exists_lem_1364 / Ω k.1) (PolynomialRingsNs2010 k) ω) := by
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [zmodZmodDef_194] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (PolynomialRingsNs2010 k ω)), ZMod.val_cast_of_lt (hlt k.1 (PolynomialRingsNs2010 k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [zmodZmodDef_194, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h_log_le_hyp_12 : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have h_le_hyp_1052 : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have val_fld_5644 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ val_fld_5822
      have h_card_le_hyp_374 : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have val_fld_6406 : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1728.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have key := core_arithmetic_prop_of_log_prime_lem_4 w (σ := σ × Fin N) (q := fun _ => matrix_linear_exists_lem_1364) (Ω := fun k => Ω k.1)
      (v := fun k => matrix_linear_exists_lem_1364 / Ω k.1) hqv (fun k => S k.1) (fun k => h_step_hyp_4828 k.1)
      (fun k X hX => h_eq_hyp_8354 k.1 X hX) h_step_hyp_33098 Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (val_fld_2002 P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (h_le_hyp_2948 k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (matrix_linear_exists_lem_1364 : ℝ) := by exact_mod_cast NeZero.pos matrix_linear_exists_lem_1364
        rw [Real.log_mul hP0.ne' polynomial_rings_eq_lem_1442.ne']
        linarith [h_log_le_hyp_12 P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [h_le_hyp_7246 k.1, pow_pos h_lt_hyp_1728 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos h_lt_hyp_1728 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := h_le_hyp_7246 k.1)
      (by
        rw [inv_le_comm₀ (pow_pos h_lt_hyp_1728 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ val_fld_5822 (by norm_num))
      (fun k => hnorm k.1 (PolynomialRingsNs2010 k) (convex_measure_prop_of_zmod_lem_218 h_step_hyp_33098 k))
      (fun P hP k Δ _ Z κ h_step_hyp_26658 h_step_hyp_52250 hH hκ => hshift k.1 (PolynomialRingsNs2010 k) (convex_measure_prop_of_zmod_lem_218 h_step_hyp_33098 k) Δ Z κ h_step_hyp_26658 h_step_hyp_52250
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (h_log_le_hyp_12 P hP) (Nat.cast_nonneg _)) h_le_hyp_1052))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z h_step_hyp_52250 hH => hpos k.1 (PolynomialRingsNs2010 k) (convex_measure_prop_of_zmod_lem_218 h_step_hyp_33098 k) Δ Z h_step_hyp_52250 (le_trans hH val_fld_6406))
      (fun k => by
        rw [← h_step_hyp_13104]
        exact h_step_hyp_22042 k.1 (PolynomialRingsNs2010 k) (convex_measure_prop_of_zmod_lem_218 h_step_hyp_33098 k))
    have e1 : core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => S k.1 (PolynomialRingsNs2010 k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1) =
        core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => S k.1 (PolynomialRingsNs2010 k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
          (fun ω (k : σ × Fin N) => zmodZmodDef_194 (Ω k.1) (matrix_linear_exists_lem_1364 / Ω k.1) (PolynomialRingsNs2010 k) ω) := by
      rw [h_step_hyp_50128]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
          (fun ω (k : σ × Fin N) => zmodZmodDef_194 (Ω k.1) (matrix_linear_exists_lem_1364 / Ω k.1) (PolynomialRingsNs2010 k) ω) := by
      rw [h_step_hyp_50128]
    rw [h_val_hyp_252, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (h_le_hyp_4212 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [h_val_hyp_252]
    exact core_arithmetic_prop_of_log_prime_lem_6 w (σ := σ × Fin N) (q := fun _ => matrix_linear_exists_lem_1364) (Ω := fun k => Ω k.1)
      (v := fun k => matrix_linear_exists_lem_1364 / Ω k.1) hqv h_step_hyp_33098 Ps (fun P k => (s k.1 P).toNNReal) val_fld_2002
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact h_le_hyp_2948 k.1 P) (fun k => h_log_le_hyp_174)

end CombinatoricsGraphNs230
end AnalyticZeroFree
