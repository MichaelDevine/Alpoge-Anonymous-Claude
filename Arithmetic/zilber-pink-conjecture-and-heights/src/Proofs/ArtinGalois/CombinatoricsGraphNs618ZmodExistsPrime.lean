module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs28
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPoly60
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs420
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem zmod_exists_of_prime_inj_lem {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    convexMeasureDef_844 p (Finset.univ.image fun v => ((c v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
        (fun s => if h : ∃ v, ((c v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = s then x (c h.choose) else 0) OnePoint.infty =
      zmodDef_6 p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (IsPrimeExistsPred20 x) OnePoint.infty := by
  have h_inj_hyp_216 : Function.Injective (algebraMap (ZMod p) (AlgClosureLoc6 p)) := (algebraMap (ZMod p) (AlgClosureLoc6 p)).injective
  have hcast : ∀ n : ℤ, linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    intro n
    simp [linear_recurrence_le_lem, map_intCast]
  have hinf : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold zmodDef_6
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) =
      Finset.univ.image fun v => ((c v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply convex_measure_eq_zero_lem_892
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  have hex : ∃ i', ((c i' : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : AlgClosureLoc6 p)) = (c i : AlgClosureLoc6 p) := OnePoint.coe_injective hex.choose_spec
    apply h_inj_hyp_216
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective _
  simp only [hinv, IsPrimeExistsPred20, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem artin_galois_eq_of_prime_zmod_lem_18 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, ConvexMeasureNs1910 n (a k)) {F : towerBound → κ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.ideal_mem_of_mvpoly_poly_lem S n a F := by
  have hU := (convex_measure_iff_lem_316 (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hU.2 (x := fun k => primeZmodDef_20 S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.convex_measure_eq_lem_180 S (ha k)).coreArithmeticDef_824 _ (hU.1 k), (Cone.convex_measure_eq_lem_180 S (ha k)).eqv.polynomial_rings_exists_lem (hU.1 k)⟩
  have h := h_step_hyp_13302.core_arithmetic_eq_lem_5520 e.toEmbedding (t := Finset.univ) (u := fun k => primeZmodDef_20 S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem artin_galois_prop_of_log_prime_lem_2 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T MatrixLinearNs540 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, ConvexMeasureNs1910 n (b i)) (h_step_hyp_1058 : 1 ≤ MatrixLinearNs540)
    (val_fld_3706 : ∀ i m μ, (b i m μ : ℝ) ≤ MatrixLinearNs540) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), convexMeasureDef_462) m μ ≤ b (none, convexMeasureDef_462) m μ ∧
      b (none, convexMeasureDef_462) (m + 1) μ ≤ b (some (.inr j), convexMeasureDef_462) m μ) {k : ℕ} (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≠ 0 → μ ≤ MatrixLinearNs540 ∧
      2 * μ / k ≤ (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ∧
      (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (val_fld_5684 : ∀ v, dist (w.zmodZmodDef P (z v))
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (x : w.W.M.F)
    (hx : dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b ∘ Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)) E) ≤ e) :
    dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image fun v => ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
        (fun s => if h : ∃ v, ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = s then w.zmodZmodDef P (z h.choose) else 0)
        OnePoint.infty)
      (w.zmodZmodDef P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * MatrixLinearNs540 * T + k * e := by
  classical
  have := (w.core P).dense
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have hij : ((none, convexMeasureDef_462) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), convexMeasureDef_462) := by simp
  set x' : ℤ → (w.core P).W'.M.F := zmodDef_344 (w.sys P h7) n b E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_step_hyp_51838 : OnePoint.infty ∉ N := by
    simp [hN]
  have prop_fld_1940 : 3 ≤ N.card := hNcard ▸ hk
  have h_step_hyp_27264 : ∀ m μ, (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≠ 0 → μ ≤ MatrixLinearNs540 ∧
      2 * μ / N.card ≤ (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ∧
      (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact val_fld_2332 m μ hd
  have h_le_hyp_5542 : 0 < MatrixLinearNs540 := by linarith
  have hw := core_arithmetic_prop_of_log_card_lem_28 (w.sys P h7) b N w.matrix_linear_mem_lem_64 hT hn hij hcard hb val_fld_3706 hsupp hint h_step_hyp_51838 prop_fld_1940 h_step_hyp_27264 h_le_hyp_5542 E hE
  have hinf := core_arithmetic_prop_of_log_card_lem_2 (w.sys P h7) b N w.matrix_linear_mem_lem_64 hT hn hij hcard hb val_fld_3706 hsupp hint h_step_hyp_51838 prop_fld_1940 h_step_hyp_27264
    h_le_hyp_5542 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have h_ncard_lt_hyp : ∀ s : ℤ, w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).convexMeasureDef_4 (x' s) := by
    intro s
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 w.combinatoricsGraphDef_32 P h7]
    rfl
  set N' : Finset (OnePoint (PrimeZmodPrimeStruct P)) := Finset.univ.image fun v => ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with hN'
  set y : OnePoint (PrimeZmodPrimeStruct P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) α) ω) with h_step_hyp_8892
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩)
  have e1 : dist (convexMeasureDef_844 (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = s then w.zmodZmodDef P (z h.choose) else 0)
      OnePoint.infty) (convexMeasureDef_844 (P : ℕ) N' (fun s => (w.core P).convexMeasureDef_4 (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v core_arithmetic_eq_lem_15176
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
          have hex : ∃ i', ((c i' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = ((c i : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← h_ncard_lt_hyp]
          exact val_fld_5684 _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (convexMeasureDef_844 (P : ℕ) N' (fun s => (w.core P).convexMeasureDef_4 (y s)) OnePoint.infty)
      ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • M₀)) ≤ 2 * MatrixLinearNs540 * T := by
    have hh : convexMeasureDef_844 (P : ℕ) N' (fun s => (w.core P).convexMeasureDef_4 (y s)) OnePoint.infty =
        (w.core P).convexMeasureDef_4 (convexMeasureDef_844 (P : ℕ) N' y OnePoint.infty) :=
      convex_measure_prop_lem_1358 (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).matrixLinearDef_900 Unit)
    have hR' : convexMeasureDef_844 (P : ℕ) N' y OnePoint.infty = zmodDef_6 (P : ℕ) N (IsPrimeExistsPred20 x') OnePoint.infty :=
      zmod_exists_of_prime_inj_lem c hc x' hcong
    rw [hh, (w.core P).convex_measure_eq_lem_1636.dist_eq, hR']
    exact hinf
  have matrix_linear_eq_lem_9940 : dist ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • M₀)) (w.zmodZmodDef P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).convexMeasureDef_4 ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).convexMeasureDef_4 M₀ := by
      simp only [Core.convexMeasureDef_4]
      exact ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ _ _
    have core_arithmetic_eq_of_has_deriv_lem_2 := artin_galois_eq_of_prime_zmod_lem_18 (w.sys P h7) (Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462))
      (a := b ∘ Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at core_arithmetic_eq_of_has_deriv_lem_2
    have hM : (w.core P).convexMeasureDef_4 M₀ = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b ∘ Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)) E := by
      rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 w.combinatoricsGraphDef_32 P h7, h_step_hyp_8892, core_arithmetic_eq_of_has_deriv_lem_2]
      rfl
    rw [hi, w.matrix_linear_eq_lem_886 P, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (convexMeasureDef_844 (P : ℕ) N' (fun s => (w.core P).convexMeasureDef_4 (y s)) OnePoint.infty)
        ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * MatrixLinearNs540 * T + k * e := by linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs420
