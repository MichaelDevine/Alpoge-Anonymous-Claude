import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
import Proofs.CoreArithmetic.CoreArithmeticNs2200CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs370ZmodNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 MatrixLinearNs370

private def tower {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {n : ℕ} {η l : ℝ}
    (T : CoreArithmeticNs106 D n η l) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : TowerConstants W n l η where
  G := T.G
  q := T.q
  f := T.f
  convex_measure_eq_zero_lem_32 E _ := T.convex_measure_eq_zero_lem_32 E
  convex_measure_le_lem_3974 := T.convex_measure_le_lem_3974
  prop_fld_906 j hj := T.convex_measure_prop_lem_922 j j le_rfl hj
  prop_fld_650 j hj E hE := by simpa using T.convex_measure_eq_of_zmod_lem_152 j hj (-1) E hE
  zmod_le_fld j hj E E' _ _ := T.zmod_le_fld j hj E E'
  convex_measure_prop_lem_922 := T.convex_measure_eq_lem_6666
  prop_fld_1926 j hj E hE := ⟨(T.convex_measure_eq_lem_2468 j hj E hE).2, CoreArithmeticNs2200.abs_eq_of_zmod_lem_2 T (by linarith [h.val_fld_5902]) hj hE⟩
  convex_measure_prop_lem_406 j hj α hα := by
    simpa only [CoreArithmeticNs2200.core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1] using (T.convex_measure_prop_lem_406 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zmod_eq_lem_122 j hj α hα := by
    simpa only [CoreArithmeticNs2200.core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1] using (T.convex_measure_prop_lem_406 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  core_arithmetic_le_of_zmod_lem_14 _ hj _ hα _ hE := CoreArithmeticNs2200.core_arithmetic_le_of_zmod_lem_14 T hj h hα hE
  prop_fld_360 := T.prop_fld_360
  core_arithmetic_eq_lem_5852 := T.core_arithmetic_eq_lem_5852
  prop_fld_494 := T.prop_fld_494
  convex_measure_eq_lem_4822 := T.convex_measure_eq_lem_4822
  val_le_lem_24 := T.zmod_eq_lem_384
  log_lt_fld := T.log_lt_fld
  prop_fld_890 j hj E₁ E₂ hE := (T.convex_measure_prop_lem_1822 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  prop_fld_334 j hj _ _ _ _ hE hs := CoreArithmeticNs2200.CombinatoricsGraphNs282.combinatorics_graph_eq_of_zmod_lem_118 (y := ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j)) (T.prop_fld_2078 j hj) hE hs
  core_arithmetic_prop_lem_3838 _ hj _ hr _ _ hE := CoreArithmeticNs2200.core_arithmetic_prop_lem_3838 T hj hE h.val_fld_5902 hr
  prop_fld_464 j hj ρ hρ E hE := ⟨(T.convex_measure_le_lem_3728 j hj ρ hρ).1.coreArithmeticDef_824 E hE, (T.convex_measure_le_lem_3728 j hj ρ hρ).2 E hE⟩
  prop_fld_1330 j hj ϱ h_lt_hyp_82 E E' hE := by
    have line : MatrixLinearNs370.mvpolyPolyDef_42 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [MatrixLinearNs370.mvpolyPolyDef_42, Int.cast_natCast]
    exact line ▸ T.zmod_le_fld_4 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_lt_hyp_82) E E' hE
  core_arithmetic_prop_of_exp_lem_12 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := CoreArithmeticNs2200.core_arithmetic_prop_of_exp_lem_12 T hj hE hk hc h hα hα₁ s
  core_arithmetic_le_lem_6334 _ hj _ _ s _ _ hk hc hE := CoreArithmeticNs2200.core_arithmetic_le_lem_6334 T hj hE hk hc s


variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def IsCoreArithmeticExistsPred474 {l : ℝ} (S : ConvexMeasureIncNs W n l η) : Prop :=
  ∃ (D : ConvexMeasureNs90 S.W) (L : WittSubspaceNs138 D η l), ∀ j, S.T.G j = (L.G j).up n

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

private theorem core_arithmetic_prop_of_zmod_lem_78 (c : Core W) {𝒥 : ConvexMeasureNs280 c.W' n η Λ} (h : CoreArithmeticPrimeNs 𝒥) {h_step_hyp_55064 : ConvexMeasureNs280 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → towerBound → ZMod (p ^ n)) a, h_step_hyp_55064.comb E a = c.convexMeasureDef_4 (𝒥.comb E a)) :
    CoreArithmeticPrimeNs h_step_hyp_55064 := by
  intro coeff_ne_zero_of_val_lem hI lam hl
  obtain ⟨ζ, zeta, exact, sum_ne_zero_of_abs_lem⟩ := h coeff_ne_zero_of_val_lem hI lam hl
  refine ⟨zmodDef_350 c ζ, matrix_linear_prop_lem_278 c zeta, exact.convexMeasureDef_4 c, fun E a hE => ?_⟩
  have absDef_114 : Heights.absDef_114 h_step_hyp_55064 E a = c.convexMeasureDef_4 (Heights.absDef_114 𝒥 E a) := e _ _
  rw [absDef_114]
  exact (congrArg (· ^ 2) (c.convex_measure_eq_lem_1636.dist_eq _ _)).trans_le (sum_ne_zero_of_abs_lem E a hE)

open Classical in
theorem core_arithmetic_eq_lem_924 (W : primeZmodDef_40 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ConvexMeasureNs280 W n η Λ, (𝒥.IsCardZmodLePred ∧ CoreArithmeticPrimeNs 𝒥) ∧ ∀ l : Λ, ∃ S : ConvexMeasureIncNs W n l η, IsCoreArithmeticExistsPred474 S ∧ ∀ (j : Fin n) E, MatrixLinearNs1134 E →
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
  exact ⟨h_step_hyp_55064, ⟨hK', core_arithmetic_prop_of_zmod_lem_78 c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.matrixLinearDef_900 Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.convexMeasureDef_4 (e l j E hE))⟩⟩

end Arithmetic2.E.CoreArithmeticNs4020
