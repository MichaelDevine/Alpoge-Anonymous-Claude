import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208Part3
import Proofs.CoreArithmetic.CoreArithmeticNs2200CoreArithmeticEqPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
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



section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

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

omit [NeZero p] in
private theorem core_arithmetic_eq_lem_9642 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) :
    primeIntegralPrimeDef p (artinGaloisDef_1432 (prodDef_102 η Λ)) (artinGaloisDef_1432 (prodDef_102 η Λ)) = sumDef_208 η Λ ∧ primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) = primeSumDef η Λ :=
  ⟨(card_sum_le_lem_60 h hl).1, (card_sum_le_lem_60 h hl).2.1⟩

open Classical in
private theorem core_arithmetic_prop_of_zmod_lem_18 [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ)
    (L : ∀ l : Λ, WittSubspaceNs138 D η l) (𝒥 : ConvexMeasureNs280 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) lam) (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : MatrixLinearNs1134 (fun ω α => E α ω)) :
    dist (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 (prodDef_102 η Λ)) n E a) (Heights.absDef_114 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * absDef_16 η)) := by
  obtain ⟨-, -, sum_ne_zero_of_abs_lem⟩ := card_sum_le_lem_60 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (ConvexMeasureNs1282.convex_measure_le_lem_882 j.2 hE)).symm
  have steps : CombinatoricsGraphNs812 p (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) := CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 fun l hl => (measurable_subset_lem (hI l hl)).smul _
  rw [S.sum_mem_lem_604 hI 𝒥 link hE a]
  exact (S.sum_le_lem_552 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (by positivity))

end Windows

open Classical in
theorem core_arithmetic_exists_lem_1224 : IsWittSubspaceEqPred1142 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 (zmod_ne_zero_of_prime_lem_22 p) W
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := c.W')
  obtain ⟨S⟩ := core_arithmetic_eq_lem_5154 D hp
  have h : ∀ l ∈ Λ, MatrixLinearNs370.ConvexMeasureNs1122 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, WittSubspaceNs138 D η l := fun l => (tensor_liouville_exists_lem_56 (h l l.2)).some
  choose T hT using fun l : Λ => core_arithmetic_eq_lem_8228 (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := convex_measure_eq_lem_2860 h hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_hyp_55064, hK', e'⟩ := c.zmod_eq_lem_188 𝒥 hK
  have hw : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ := ⟨h, hd⟩
  refine ⟨h_step_hyp_55064, ⟨hK', fun coeff_ne_zero_of_val_lem hI lam val_fld_4140 => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.matrixLinearDef_900 Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.convexMeasureDef_4 (e l j E hE))⟩⟩
  have ok := core_arithmetic_prop_lem_294 hw coeff_ne_zero_of_val_lem hI val_fld_4140
  obtain ⟨ξ, hξ⟩ := sc p W c D S (prodDef_102 η Λ) lam m prime_mem_lem_34 (prime_lt_lem_16 hI) ok
  obtain ⟨ackermannBound, IsPrimeSumMemPred⟩ := core_arithmetic_eq_lem_9642 hw val_fld_4140
  have zeta := S.convex_measure_prop_lem_1608 (n := m + 1) ok.pf ok.le
  rw [ackermannBound, IsPrimeSumMemPred] at zeta
  rw [ackermannBound] at hξ
  refine ⟨zmodDef_350 c (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 (prodDef_102 η Λ)) (m + 1)), ξ, matrix_linear_prop_lem_278 c zeta, hξ, fun E a hE => ?_⟩
  have absDef_114 : Heights.absDef_114 h_step_hyp_55064 E a = c.convexMeasureDef_4 (Heights.absDef_114 𝒥 E a) := e' _ _
  rw [absDef_114]
  exact (congrArg (· ^ 2) (c.convex_measure_eq_lem_1636.dist_eq _ _)).trans_le
    (core_arithmetic_prop_of_zmod_lem_18 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok val_fld_4140 E a hE)

end Arithmetic2.AllDegreesForm
