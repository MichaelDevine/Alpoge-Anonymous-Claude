module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic368Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370Prime62
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart10
import Proofs.CoreArithmetic.CoreArithmeticNs2200TensorLiouvilleEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ZmodNeZeroPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2200CoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1532Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart3
import all Proofs.ConvexMeasure.MatrixLinearNs370TowerPart2
import all Proofs.ConvexMeasure.MatrixLinearNs370Mono
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370

def sumDef_208 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2
def primeSumDef (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (polynomial_rings_prop_lem_12 η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def CoreArithmeticPrimeNs (𝒥 : ConvexMeasureNs280 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) →
    ∃ ζ : Heights.SchemesCurvesNs758 W n,
    Heights.ZmodZmodStruct ζ (sumDef_208 η Λ) (primeSumDef η Λ) lam ∧ PolynomialRingsNs34 ζ (sumDef_208 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      MatrixLinearNs1134 (fun ω α => E α ω) →
      dist (ζ E a) (Heights.absDef_114 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * absDef_16 η))

theorem core_arithmetic_eq_lem_8228 [W.IsDense] {D : ConvexMeasureNs90 W} {l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (L : WittSubspaceNs138 D η l) (n : ℕ) :
    ∃ T : CoreArithmeticNs106 D n η l, ∀ j, T.G j = (L.G j).up n :=
  CoreArithmeticNs2200.tensor_liouville_eq_lem_190 h L n

private def prodDef_102 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, coreArithmeticDef_804 η l

private theorem prime_mem_lem_34 : IsOpen (prodDef_102 η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem core_arithmetic_lt_lem_522 {l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) :
    0 < (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2 := by
  have convexMeasureDef_642 : (0 : ℝ) < l := by linarith [h.sum_le_lem_8]
  rw [polynomial_rings_prop_lem_12, lo]; nlinarith [mul_pos (mul_pos convexMeasureDef_642 convexMeasureDef_642) h.val_fld_3528, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem core_arithmetic_prop_lem_294 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (coeff_ne_zero_of_val_lem : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) :
    ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) lam := by
  refine ⟨convex_measure_eq_of_measurable_lem_10 prime_mem_lem_34.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ prodDef_102 η Λ
    · obtain ⟨l, hl', h_step_hyp_22498⟩ := Set.mem_iUnion₂.1 hμ
      rw [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact h_step_hyp_22498.2.le.trans (hl l hl')
    · rw [artinGaloisDef_1432, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : primeIntegralPrimeDef p (artinGaloisDef_1432 (prodDef_102 η Λ)) (artinGaloisDef_1432 (prodDef_102 η Λ)) = _ := (card_sum_le_lem_60 h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => core_arithmetic_lt_lem_522 (h.par l hl')) coeff_ne_zero_of_val_lem

open Classical in
private theorem core_arithmetic_prop_lem_2278 [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
    (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (L : ∀ l : Λ, WittSubspaceNs138 D η l) (𝒥 : ConvexMeasureNs280 W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    CoreArithmeticPrimeNs 𝒥 := by
  intro coeff_ne_zero_of_val_lem hI lam hl
  have ok := core_arithmetic_prop_lem_294 h coeff_ne_zero_of_val_lem hI hl
  obtain ⟨k, k₁, det_le_lem_16⟩ := card_sum_le_lem_60 h hl
  refine ⟨S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 (prodDef_102 η Λ)) n, by rw [sumDef_208, primeSumDef, ← k, ← k₁]; exact S.convex_measure_prop_lem_1608 ok.pf ok.le,
    by rw [sumDef_208, ← k]; exact S.exact prime_mem_lem_34 (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.sum_mem_lem_604 hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (ConvexMeasureNs1282.convex_measure_le_lem_882 (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.sum_le_lem_552 ok.pf (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 fun l hl => (measurable_subset_lem (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left det_le_lem_16 (by positivity))

private theorem CoreArithmeticPrimeNs.convexMeasureDef_4 (c : Core W) {𝒥 : ConvexMeasureNs280 c.W' n η Λ} (h : CoreArithmeticPrimeNs 𝒥)
    {h_step_hyp_55064 : ConvexMeasureNs280 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → towerBound → ZMod (p ^ n)) a,
      h_step_hyp_55064.comb E a = c.convexMeasureDef_4 (𝒥.comb E a)) :
    CoreArithmeticPrimeNs h_step_hyp_55064 := by
  intro coeff_ne_zero_of_val_lem hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h coeff_ne_zero_of_val_lem hI lam hl
  refine ⟨zmodDef_350 c ζ, matrix_linear_prop_lem_278 c hz, PolynomialRingsNs34.convexMeasureDef_4 c hx, fun E a hE => ?_⟩
  rw [Heights.absDef_114, e]
  exact (c.convex_measure_eq_lem_1636.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem core_arithmetic_eq_lem_12324 (W : primeZmodDef_40 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ConvexMeasureNs280 W n η Λ, (𝒥.IsCardZmodLePred ∧ CoreArithmeticPrimeNs 𝒥) ∧ ∀ l : Λ, ∃ S : ConvexMeasureIncNs W n l η,
      ∀ (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.convexMeasureDef_4 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 (zmod_ne_zero_of_prime_lem_22 p) W
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := c.W')
  obtain ⟨S⟩ := core_arithmetic_eq_lem_5154 D hp
  have par : ∀ l ∈ Λ, MatrixLinearNs370.ConvexMeasureNs1122 p η l := fun l hl' =>
    MatrixLinearNs370.ConvexMeasureNs1122.convex_measure_prop_lem_1056 hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, WittSubspaceNs138 D η l := fun l => (tensor_liouville_exists_lem_56 (par l l.2)).some
  choose T hT using fun l : Λ => core_arithmetic_eq_lem_8228 (par l l.2) (L l) n
  obtain ⟨𝒥, core_arithmetic_eq_lem_8050, unit⟩ := convex_measure_eq_lem_2860 par hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_hyp_55064, h_step_hyp_39162, he⟩ := c.zmod_eq_lem_188 𝒥 core_arithmetic_eq_lem_8050
  refine ⟨h_step_hyp_55064, ⟨h_step_hyp_39162, CoreArithmeticPrimeNs.convexMeasureDef_4 c (core_arithmetic_prop_lem_2278 S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : ConvexMeasureIncNs W n l η :=
    { W := c.W'
      φ := c.φ
      matrixLinearDef_900 := c.matrixLinearDef_900 Unit
      convex_measure_eq_lem_3386 := c.g
      prop_fld_184 := c.F
      T := tower (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.convexMeasureDef_4 (unit l j E hE)

end Prime

theorem core_arithmetic_eq_lem_12510 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C} (h : d.IsLogLePred30 C) :
    primeDef_62 d fun p _ _ _ 𝒥 => CoreArithmeticPrimeNs (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := convex_measure_le_lem_1092 (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := log_le_lem_254 (hc.and ((convex_measure_le_lem_2348 n (by omega : 1 ≤ C₀)).and (convex_measure_le_lem_3066 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J matrix_eq_zero_lem_168 h_le_hyp_664 log_le_lem_474 Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have polynomial_rings_eq_lem_4406 : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have matrix_linear_le_lem_824 : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) polynomial_rings_eq_lem_4406)
  have val_fld_1200 : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (matrix_eq_zero_lem_168 l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    core_arithmetic_eq_lem_12324 (A.res p) n η Λ (by positivity) val_fld_1200
      (fun l hl => ⟨(polynomial_rings_mem_of_mvpoly_poly_lem_170 l hl).1, (polynomial_rings_mem_of_mvpoly_poly_lem_170 l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 h_measurable_hyp_16 site h_step_hyp_41090 using ex
  refine ⟨𝒥, fun p h h' => h_measurable_hyp_16 p h h', fun l j z L hz hz' hL => ?_⟩
  have P := matrix_eq_zero_lem_168 l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : ConvexMeasureNs1988 A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have h_step_hyp_62018 : 10 * Sc.CoreArithmeticNs2686 ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.CoreArithmeticNs2686 ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z h_step_hyp_62018 hz' L hL
  obtain ⟨schemes_curves_prop_lem_1272, hcard, h_step_hyp_58940⟩ := hlift
  have h_ne_zero_hyp_608 : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, schemes_curves_prop_lem_1272, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE h_eq_hyp_6382 h_step_hyp_15964 hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.MatrixLinearNs108 ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * absDef_16 η * z := by
      simp only [Sc.MatrixLinearNs108, Sc.t, Sc.IsConvexMeasureLePred]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ h_ne_zero_hyp_608 (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set CombinatoricsGraphNs16) :=
      fun ω ω' e => by simp only [convex_measure_iff_lem_274.2 h_eq_hyp_6382 e, convex_measure_iff_lem_274.2 h_step_hyp_15964 e]
    have hat : ConvexMeasureNs1482 ⟨J, l⟩ E L := ⟨hE, by
      simpa [matrixLinearDef_666, abs_eq_lem_698 dep] using hpr⟩
    rw [h_step_hyp_41090 p h h' l j E hE]
    refine (h_step_hyp_58940 ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.coreArithmeticDef_1504, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end PlacedTensorLiouville.MatrixLinearNs1650
