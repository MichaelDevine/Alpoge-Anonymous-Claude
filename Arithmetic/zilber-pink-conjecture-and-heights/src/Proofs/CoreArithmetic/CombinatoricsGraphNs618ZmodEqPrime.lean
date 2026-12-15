module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureInj
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegralsConvexMeasureLe
import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
import Proofs.ConvexMeasure.LocSumMem1968

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 ConvexMeasureIntegralsNs

section General

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}

private theorem zmod_eq_of_prime_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → towerBound → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    zmodDef_344 S n b E i j s =
      Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold zmodDef_344 zmodZmodDef_24
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem core_arithmetic_eq_lem_11714 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898.matrix_linear_eq_lem_8256 hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem sum_eq_lem_1386 {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end General

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem core_arithmetic_prop_of_log_card_lem_4 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    let x := zmodDef_344 S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, norm_integral_eq_of_measurable_lem (x s) ^ 2 = sumPrimeSpectrumDef_2 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumPrimeSpectrumDef_2 p n b - 2 * N.card * sumIntegralDef_4 p n (b none) (b (some (.inr j))) ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (zmodDef_6 p N (IsPrimeExistsPred20 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * MatrixLinearNs540 * T := by
  intro x
  have coeff_ne_zero_of_val_lem : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => zmod_eq_of_prime_lem_6 S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), MatrixLinearNs1134 fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.zmod_eq_lem_790 S hb coeff_ne_zero_of_val_lem 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne coeff_ne_zero_of_val_lem.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have core_arithmetic_exists_lem_758 : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := coeff_ne_zero_of_val_lem.symm
  have hac : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (val_fld_2332 m μ h0).2
  have h_step_hyp_11682 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v core_arithmetic_eq_lem_15176 h => h_step_hyp_51838 (h ▸ core_arithmetic_eq_lem_15176)
  have IsConvexMeasureExistsPred82 : Indep (fun ω α => E α ω) (fun _ : towerBound => ()) := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1
  have hy : ∀ v ∈ N, ConvexMeasureConeNs2 (fun _ : towerBound => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _
  have hL : ∀ r, zmodDef_6 p N (IsPrimeExistsPred20 x) r = zmodDef_6 p N (fun v => Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω => Function.update
      (fun α => E α ω) none (absZmodDef_14 (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.convex_measure_eq_lem_7684 N r fun v core_arithmetic_eq_lem_15176 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd core_arithmetic_eq_lem_15176 h_step_hyp_51838
    | coe w =>
      rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.IsCardLePred66 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have h_mem_hyp_2010 : ∀ w : ZMod p, zmodDef_6 p N (IsPrimeExistsPred20 x) w = (N.card : ℝ≥0) • Cone.ideal_mem_of_mvpoly_poly_lem S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.convex_measure_prop_of_card_zmod_lem_18 S hW hb coeff_ne_zero_of_val_lem hac hk hd h_step_hyp_11682 hE IsConvexMeasureExistsPred82 hy w).trans ?_
    rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    simp only [Int.cast_natCast]
    rfl
  have h_lt_hyp_660 : (0 : ℝ) < N.card := by exact_mod_cast core_arithmetic_exists_lem_758
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, Cone.sum_eq_lem_664 S hb hb (hU _)]
    rfl
  · rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.matrix_linear_mem_lem_1990 N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.convex_measure_prop_of_card_zmod_lem_24 S hW hb coeff_ne_zero_of_val_lem hac hk hd h_step_hyp_11682 hE IsConvexMeasureExistsPred82 hy 0).symm
    rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662]
    have h0 : norm_integral_eq_of_measurable_lem (0 : W.M.F) = 0 := by simp [norm_integral_eq_of_measurable_lem]
    have hs := sum_eq_lem_1386 b coeff_ne_zero_of_val_lem (b none - t) (b (some (.inr j)) + t) (fun a => Cone.matrixMatrixDef_4 p n a a)
    rw [h0, hs]
    have hg := convex_measure_le_lem_3644 (p := p) (n := n) hW core_arithmetic_exists_lem_758 hlo (hb none) (hb _) (fun m μ => hint m μ) val_fld_2332
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * sumIntegralDef_4 p n (b none) (b (some (.inr j)))) =
        2 * N.card * sumIntegralDef_4 p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold sumPrimeSpectrumDef_2
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have zmodDef_48 : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ zmodDef_48, h_mem_hyp_2010, hxs, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
    have hst := convex_measure_prop_lem_724 core_arithmetic_exists_lem_758 hlo hlh (hb none) (hb _) (fun m μ => hint m μ) val_fld_2332
    have hA : ∀ β, ConvexMeasureNs1910 n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne coeff_ne_zero_of_val_lem] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have matrix_linear_exists_lem_288 : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := convex_measure_le_lem_570 (a := b none) (c := b (some (.inr j))) core_arithmetic_exists_lem_758 hlo hlh val_fld_2332 m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have matrix_linear_exists_lem_1318 := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg matrix_linear_exists_lem_1318]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne coeff_ne_zero_of_val_lem, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg matrix_linear_exists_lem_1318]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) h_lt_hyp_660.le
    have hsum : ∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => log_le_of_prime_abs_lem (matrix_linear_exists_lem_288 β)
        _ = _ := by simp
    have key := (Cone.sum_eq_lem_2412 S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.ideal_mem_of_mvpoly_poly_lem S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have h_step_hyp_61424 : 0 ≤ X := dist_nonneg
    have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have h_step_hyp_36950 : hi ^ 2 ≤ MatrixLinearNs540 ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * MatrixLinearNs540) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * MatrixLinearNs540 ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) h_step_hyp_36950 (sq_nonneg _) (by positivity)
        _ = (T * MatrixLinearNs540) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end AnalyticZeroFree
