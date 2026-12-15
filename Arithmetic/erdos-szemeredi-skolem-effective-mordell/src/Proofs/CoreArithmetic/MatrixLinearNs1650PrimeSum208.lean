module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic368
public import Proofs.ConvexMeasure.MatrixLinearNs370Prime62
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExists
import Proofs.CoreArithmetic.CoreArithmeticNs2200TensorLiouvilleEq
import Proofs.CoreArithmetic.MatrixLinearNs370ZmodNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import Proofs.CoreArithmetic.CoreArithmeticNs2200CoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1532
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLe
import all Proofs.ConvexMeasure.MatrixLinearNs370Tower
import all Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart11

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
  Λ.Nonempty → (∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) → ∃ ζ : Heights.SchemesCurvesNs758 W n,
    Heights.ZmodZmodStruct ζ (sumDef_208 η Λ) (primeSumDef η Λ) lam ∧ PolynomialRingsNs34 ζ (sumDef_208 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      MatrixLinearNs1134 (fun ω α => E α ω) →
      dist (ζ E a) (Heights.absDef_114 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * absDef_16 η))

set_option linter.unusedSectionVars false in
theorem core_arithmetic_eq_lem_8228 [W.IsDense] {D : ConvexMeasureNs90 W} {l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (n : ℕ) :
    ∃ T : CoreArithmeticNs106 D n η l, ∀ j, T.G j = (L.G j).up n :=
  CoreArithmeticNs2200.tensor_liouville_eq_lem_190 h L n

private def prodDef_102 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, coreArithmeticDef_804 η l

private theorem prime_mem_lem_34 : IsOpen (prodDef_102 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem prime_lt_lem_16 (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) : prodDef_102 η Λ ⊆ matrix_linear_eq_lem_80 p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem core_arithmetic_lt_lem_386 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (coeff_ne_zero_of_val_lem : Λ.Nonempty) : 0 < sumDef_208 η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) coeff_ne_zero_of_val_lem
  obtain ⟨-, val_fld_3528, val_fld_1200, sqrtNormIntegralDef, -⟩ := h.par l hl
  have convex_measure_le_lem_4258 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have val_fld_2630 : lo η l < polynomial_rings_prop_lem_12 η l := by rw [lo, polynomial_rings_prop_lem_12]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem core_arithmetic_prop_lem_294 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (coeff_ne_zero_of_val_lem : Λ.Nonempty) (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) lam where
  pf := convex_measure_eq_of_measurable_lem_10 prime_mem_lem_34.measurableSet (prime_lt_lem_16 hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_step_hyp_22598, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_step_hyp_22598))
  pos := (card_sum_le_lem_60 h hl).1 ▸ core_arithmetic_lt_lem_386 h coeff_ne_zero_of_val_lem

open Classical in
private theorem core_arithmetic_prop_lem_2278 [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ)
    (L : ∀ l : Λ, WittSubspaceNs138 D η l) (𝒥 : ConvexMeasureNs280 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    CoreArithmeticPrimeNs 𝒥 := by
  intro coeff_ne_zero_of_val_lem hI lam hl
  have ok := core_arithmetic_prop_lem_294 h coeff_ne_zero_of_val_lem hI hl
  obtain ⟨ackermannBound, IsPrimeSumMemPred, sum_ne_zero_of_abs_lem⟩ := card_sum_le_lem_60 h hl
  have zeta := S.convex_measure_prop_lem_1608 (n := n) ok.pf ok.le
  have exact := S.exact prime_mem_lem_34 (prime_lt_lem_16 hI) ok n
  rw [prodDef_102, ackermannBound] at zeta exact
  rw [IsPrimeSumMemPred] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (ConvexMeasureNs1282.convex_measure_le_lem_882 j.2 hE)).symm
  have steps : CombinatoricsGraphNs812 p (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) := CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 fun l hl => (measurable_subset_lem (hI l hl)).smul _
  rw [S.sum_mem_lem_604 hI 𝒥 link hE a]
  exact (S.sum_le_lem_552 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (by positivity))

private theorem CoreArithmeticPrimeNs.convexMeasureDef_4 (c : Core W) {𝒥 : ConvexMeasureNs280 c.W' n η Λ} (h : CoreArithmeticPrimeNs 𝒥) {h_step_hyp_55064 : ConvexMeasureNs280 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → towerBound → ZMod (p ^ n)) a, h_step_hyp_55064.comb E a = c.convexMeasureDef_4 (𝒥.comb E a)) :
    CoreArithmeticPrimeNs h_step_hyp_55064 := by
  intro coeff_ne_zero_of_val_lem hI lam hl
  obtain ⟨ζ, zeta, exact, sum_ne_zero_of_abs_lem⟩ := h coeff_ne_zero_of_val_lem hI lam hl
  refine ⟨zmodDef_350 c ζ, matrix_linear_prop_lem_278 c zeta, exact.convexMeasureDef_4 c, fun E a hE => ?_⟩
  have absDef_114 : Heights.absDef_114 h_step_hyp_55064 E a = c.convexMeasureDef_4 (Heights.absDef_114 𝒥 E a) := e _ _
  rw [absDef_114]
  exact (congrArg (· ^ 2) (c.convex_measure_eq_lem_1636.dist_eq _ _)).trans_le (sum_ne_zero_of_abs_lem E a hE)

open Classical in
theorem core_arithmetic_eq_lem_12324 (W : primeZmodDef_40 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ConvexMeasureNs280 W n η Λ, (𝒥.IsCardZmodLePred ∧ CoreArithmeticPrimeNs 𝒥) ∧ ∀ l : Λ, ∃ S : ConvexMeasureIncNs W n l η, ∀ (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.convexMeasureDef_4 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 (zmod_ne_zero_of_prime_lem_22 p) W
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := c.W')
  obtain ⟨S⟩ := core_arithmetic_eq_lem_5154 D hp
  have h : ∀ l ∈ Λ, MatrixLinearNs370.ConvexMeasureNs1122 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, WittSubspaceNs138 D η l := fun l => (tensor_liouville_exists_lem_56 (h l l.2)).some
  choose T hT using fun l : Λ => core_arithmetic_eq_lem_8228 (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := convex_measure_eq_lem_2860 h hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_hyp_55064, hK', e'⟩ := c.zmod_eq_lem_188 𝒥 hK
  have ex : CoreArithmeticPrimeNs 𝒥 := core_arithmetic_prop_lem_2278 S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨h_step_hyp_55064, ⟨hK', ex.convexMeasureDef_4 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.matrixLinearDef_900 Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.convexMeasureDef_4 (e l j E hE))⟩⟩
end Prime

theorem core_arithmetic_eq_lem_12510 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C} (h : d.IsLogLePred30 C) :
    primeDef_62 d fun p _ _ _ 𝒥 => CoreArithmeticPrimeNs (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := convex_measure_le_lem_1092 (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := log_le_lem_254 (hc.and ((convex_measure_le_lem_2348 n (C₀ := C₀) (by omega)).and (convex_measure_le_lem_2518.and (convex_measure_le_lem_3066 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H matrix_eq_zero_lem_168 ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have val_fld_128 : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    core_arithmetic_eq_lem_12324 (p := p) (A.res p) n _ Λ hη val_fld_128 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (matrix_eq_zero_lem_168.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.CoreArithmeticNs2686 ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, schemes_curves_prop_lem_1272, h_step_hyp_23802, h_step_hyp_58940⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, schemes_curves_prop_lem_1272, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, h_step_hyp_23802, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.MatrixLinearNs108, Sc.t, Sc.IsConvexMeasureLePred]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_lin_indep_not_hyp : DependsOn (fun ω => E ω ≠ matrixLinearDef_666 _ L ω) (I : Set CombinatoricsGraphNs16) := fun ω ω' hω => by
      simp only [matrixLinearDef_666, convex_measure_iff_lem_274.2 hI hω, convex_measure_iff_lem_274.2 hI' hω]
    have := h_step_hyp_58940 ⟨p, h₁, h₂⟩ hp E ⟨hE, (abs_eq_lem_698 h_lin_indep_not_hyp).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.coreArithmeticDef_1504, Sc.t]; linarith)

end PlacedTensorLiouville.MatrixLinearNs1650
