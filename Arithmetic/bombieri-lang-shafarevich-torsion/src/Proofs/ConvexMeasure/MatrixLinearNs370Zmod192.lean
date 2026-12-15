module

public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)
namespace ConvexMeasureNs90
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, ConvexMeasureNs1140 p (β α))
  {E : Option σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def zmodDef_192 (β : σ → ℝ → ℝ≥0) (E : Option σ → towerBound → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  FilteredRingGrading.IsIntegralLePred10 (D.zmod_eq_of_measurable_lem_2 γ (E none)) (D.zmodDef_96 β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem zmod_eq_lem_544 : ConvexMeasureConeNs2 (fun ω α => E (some α) ω) (D.zmodDef_96 β fun α => E (some α)) :=
  D.convex_measure_eq_lem_2396 hβ (hE.tensor_liouville_eq_of_matrix_lem (Option.some_injective σ))

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_94 (hγ : ConvexMeasureNs1140 p γ) {E' : Option σ → towerBound → ZMod p} (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω o => E' o ω) :
    D.zmodDef_192 β E a γ = D.zmodDef_192 β E' a γ := by
  obtain ⟨g, hg⟩ := hE.convex_measure_eq_lem_6604 h_exp_le_hyp_114
  rw [zmodDef_192, ← convex_measure_eq_lem_4780 g, D.eqv γ hγ g _ (hE.mvpoly_poly_eq_lem none), D.convex_measure_eq_lem_7564 g hβ (hE.tensor_liouville_eq_of_matrix_lem (Option.some_injective σ))]
  simp only [hg, zmodDef_192]

private theorem convex_measure_exists_lem_500 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ (E none)) ∧ Φ.Rep f' (D.zmod_eq_of_measurable_lem_2 γ' (E none)) ∧ Φ.Rep g (D.zmodDef_96 β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.convex_measure_exists_lem_52 hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), sum_mem_of_measurable_lem_6 _ fun α => rep (.inr α)⟩

theorem convex_measure_eq_lem_3868 (hγ : ConvexMeasureNs1140 p γ) (c : ℝ≥0) : D.zmodDef_192 β E a (c • γ) = c ^ 2 * D.zmodDef_192 β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, norm_le_lem_972, -, polynomial_rings_eq_lem_3886⟩ := D.convex_measure_exists_lem_500 hβ hE hγ hγ
  rw [zmodDef_192, D.smul hγ (hE.mvpoly_poly_eq_lem none), FilteredRingGrading.Flat.integral_eq_zero_lem_40 norm_le_lem_972 polynomial_rings_eq_lem_3886, zmodDef_192]

theorem abs_le_lem_1004 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    |√(D.zmodDef_192 β E a γ) - √(D.zmodDef_192 β E a γ')| ≤ dist (D.zmod_eq_of_measurable_lem_2 γ (E none)) (D.zmod_eq_of_measurable_lem_2 γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, norm_le_lem_972, h_step_hyp_25788, polynomial_rings_eq_lem_3886⟩ := D.convex_measure_exists_lem_500 hβ hE hγ hγ'
  exact FilteredRingGrading.Flat.abs_le_lem_76 norm_le_lem_972 h_step_hyp_25788 polynomial_rings_eq_lem_3886 a

theorem convex_measure_eq_lem_4588 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.zmodDef_192 β E a (γ + γ') = D.zmodDef_192 β E a γ + D.zmodDef_192 β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, norm_le_lem_972, h_step_hyp_25788, polynomial_rings_eq_lem_3886⟩ := D.convex_measure_exists_lem_500 hβ hE hγ hγ'
  have IsCombinatoricsGraphLtPred14 := D.zmod_eq_lem_544 hβ hE
  rw [zmodDef_192, D.add hγ hγ' (hE.mvpoly_poly_eq_lem none)]
  refine D.convex_measure_eq_lem_876 hγ (hE.mvpoly_poly_eq_lem none) hE.1 (D.convex_measure_eq_lem_6630 hγ' hE none)
    (IsCombinatoricsGraphLtPred14.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.convex_measure_eq_zero_lem_1080 hγ hE (fun α => Option.some_ne_none α) IsCombinatoricsGraphLtPred14) norm_le_lem_972 h_step_hyp_25788 polynomial_rings_eq_lem_3886 a
  simp only [D.integral_eq_lem_164 hγ hγ' (hE.mvpoly_poly_eq_lem none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem log_card_abs_eq_lem_2 : D.zmodDef_192 β E a 1 = val ((D.zmodDef_96 β fun α => E (some α)).step a) * Real.log p := by
  rw [zmodDef_192, D.one _ (hE.mvpoly_poly_eq_lem none),
    FilteredRingGrading.convex_measure_eq_lem_5150 (convex_measure_eq_lem_3658 (hE.convex_measure_eq_lem_4506 fun α => Option.some_ne_none α) (D.zmod_eq_lem_544 hβ hE)),
    convex_measure_eq_lem_5852 (hE.mvpoly_poly_eq_lem none).1, (hE.mvpoly_poly_eq_lem none).H, ZMod.card]

private abbrev absDef_520 (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem convex_measure_eq_lem_7160 (hγ : ConvexMeasureNs1140 p γ) : D.zmodDef_192 β E a (γ ∘ IsAbsExistsPred256 p √2) = D.zmodDef_192 β E a γ := by
  have hr : ConvexMeasureNs1140 p (γ ∘ IsAbsExistsPred256 p √2) := hγ.IsAbsExistsPred256 (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p (Σ o, Fin (absDef_520 σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power_2 (absDef_520 σ) (by rintro (_ | _) <;> simp) hE h_exp_le_hyp_114
  let i : Fin 2 → Option σ → Σ o, Fin (absDef_520 σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have deriv_norm_eventually_lem := fun l => h_exp_le_hyp_114.tensor_liouville_eq_of_matrix_lem (hi l)
  set y := D.zmodDef_96 β fun α => E' ⟨some α, 0⟩ with hy
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (fun ω α => E' ⟨some α, 0⟩ ω) y := D.zmod_eq_lem_544 hβ (deriv_norm_eventually_lem 0)
  have transfer : D.zmodDef_192 β E a γ = FilteredRingGrading.IsIntegralLePred10 ((NNReal.sqrt 2)⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin 2 =>
      D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, l⟩)) y a := by
    have left : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.zmodDef_96 β fun α => E (some α) := by
      rw [convex_measure_eq_lem_2378]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [convex_measure_eq_lem_2378]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [core_arithmetic_prop_lem_1546] using D.convex_measure_eq_lem_7508 (hβ α) (h_exp_le_hyp_114.mvpoly_poly_eq_lem _) (q := 1) (n := 0) rfl
    rw [zmodDef_192, ← (hx none ⟨γ, hγ⟩).1, ← left, integral_eq_lem_136, ← integral_eq_lem_136 ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.convex_measure_exists_lem_52 h_exp_le_hyp_114 id (fun j => j.1.elim (γ ∘ IsAbsExistsPred256 p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := sum_mem_of_measurable_lem_6 _ fun α => rep ⟨some α, 0⟩
  have convexMeasureDef_866 : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := convexMeasureDef_866 0
  have r₁ := convexMeasureDef_866 1
  have sum_mem_lem_1854 := sum_mem_of_measurable_lem_6 Finset.univ convexMeasureDef_866
  have two : (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin 2 => D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, l⟩)) =
      D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, 0⟩) ⊞₂ D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, 1⟩) :=
    FilteredRingGrading.Flat.convex_measure_mem_lem_14 (by simpa only [Fin.sum_univ_two] using sum_mem_lem_1854) (Φ.add r₀ r₁)
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, 0⟩)) (D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.convex_measure_eq_zero_lem_1080 hr h_exp_le_hyp_114 (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).polynomial_rings_exists_lem (h_exp_le_hyp_114.mvpoly_poly_eq_lem _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, FilteredRingGrading.Flat.integral_eq_zero_lem_40 (Φ.add r₀ r₁) ry, D.convex_measure_eq_lem_876 hr (h_exp_le_hyp_114.mvpoly_poly_eq_lem _) h_exp_le_hyp_114.1 (D.convex_measure_eq_lem_6630 hr h_exp_le_hyp_114 _)
    (polynomial_rings_eq_lem_7266.mono fun _ _ e => funext fun α => congrFun e _) matrix_linear_eq_zero_lem_1342 (D.convex_measure_eq_zero_lem_1080 hr h_exp_le_hyp_114 (by simp) polynomial_rings_eq_lem_7266) r₀ r₁ ry]
  have e₀ := D.convex_measure_eq_of_zmod_lem_94 hβ hE a hr (deriv_norm_eventually_lem 0)
  have e₁ := D.convex_measure_eq_of_zmod_lem_94 hβ hE a hr (deriv_norm_eventually_lem 1)
  change _ = _ * (D.zmodDef_192 β (fun o => E' (i 0 o)) a _ + D.zmodDef_192 β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem convex_measure_eq_of_measurable_lem_166 {I : Set ℝ} (hI : MeasurableSet I) :
    norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have convex_measure_ne_zero_lem_166 : ConvexMeasureNs1140 p (I.indicator 1) := (ConvexMeasureNs1140.const 1).convex_measure_prop_of_measurable_lem_4 hI
  rw [← convex_measure_eq_zero_lem_266, D.integral_eq_lem_164 convex_measure_ne_zero_lem_166 convex_measure_ne_zero_lem_166 (hE.mvpoly_poly_eq_lem none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem convex_measure_eq_of_measurable_lem_60 (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.zmodDef_192 β E a (I.indicator 1) = val ((D.zmodDef_96 β fun α => E (some α)).step a) * D.m.real I := by
  have := D.convex_measure_eq_zero_lem_1038
  have convex_measure_ne_zero_lem_166 : ∀ {I : Set ℝ}, MeasurableSet I → ConvexMeasureNs1140 p (I.indicator 1) := (ConvexMeasureNs1140.const 1).convex_measure_prop_of_measurable_lem_4
  have le : ∀ I, MeasurableSet I → D.zmodDef_192 β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (FilteredRingGrading.convex_measure_le_lem_4072 _ _ _).trans_eq (D.convex_measure_eq_of_measurable_lem_166 hE hI)
  obtain ⟨ν, _, hν⟩ := measurable_eq_of_disjoint_lem D.m (fun I => D.zmodDef_192 β E a (I.indicator 1))
    (fun _ _ => FilteredRingGrading.convex_measure_le_lem_1948 _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.convex_measure_eq_lem_4588 hβ hE a (convex_measure_ne_zero_lem_166 hI) (convex_measure_ne_zero_lem_166 hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.log_card_abs_eq_lem_2 hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.zmodDef_96 β fun α => E (some α)).step a) = s := ⟨⟨_, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.convex_measure_eq_zero_lem_168)) measureReal_nonneg)
  have inv : ν.map (IsAbsExistsPred256 p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable_eq_lem_40 _) hI, hν _ (measurable_eq_lem_40 _ hI), hν _ hI,
      ← D.convex_measure_eq_lem_7160 hβ hE a (convex_measure_ne_zero_lem_166 hI)]
    rfl)
  have eq := convex_measure_eq_of_log_lem_8 hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable_eq_lem_40 _).aemeasurable, inv])
  rw [D.convex_measure_eq_lem_2316 hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem convex_measure_eq_lem_4164 (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.zmodDef_192 β E a f = val ((D.zmodDef_96 β fun α => E (some α)).step a) * norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have convex_measure_ne_zero_lem_166 : ConvexMeasureNs1140 p (I.indicator 1) := (ConvexMeasureNs1140.const 1).convex_measure_prop_of_measurable_lem_4 hI
    rw [e, D.convex_measure_eq_lem_3868 hβ hE a convex_measure_ne_zero_lem_166, D.smul convex_measure_ne_zero_lem_166 (hE.mvpoly_poly_eq_lem none), convex_measure_eq_lem_6884, mul_pow, D.convex_measure_eq_of_measurable_lem_166 hE hI,
      D.convex_measure_eq_of_measurable_lem_60 hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : ConvexMeasureNs1140 p f := tendsto_prime_integral_exists_lem f
    have logSuppCoeffDef : ConvexMeasureNs1140 p g := tendsto_prime_integral_exists_lem g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.convex_measure_eq_lem_4588 hβ hE a pf logSuppCoeffDef zero, hf, hg, D.add pf logSuppCoeffDef (hE.mvpoly_poly_eq_lem none), convex_measure_le_lem_3988,
      D.integral_eq_lem_164 pf logSuppCoeffDef (hE.mvpoly_poly_eq_lem none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem convex_measure_eq_lem_5594 (hp : 3 ≤ p) (hγ : ConvexMeasureNs1140 p γ) :
    D.zmodDef_192 β E a γ = val ((D.zmodDef_96 β fun α => E (some α)).step a) * norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 γ (E none)) ^ 2 := by
  have := D.convex_measure_eq_zero_lem_1038
  obtain ⟨f, hf⟩ := hγ.tendsto_integral_eq_lem_12 D.convex_measure_eq_zero_lem_168
  have sum_ne_zero_of_abs_lem : Tendsto (fun n => dist (D.zmod_eq_of_measurable_lem_2 (f n) (E none)) (D.zmod_eq_of_measurable_lem_2 γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.integral_eq_lem_174 (tendsto_prime_integral_exists_lem _) hγ (hE.mvpoly_poly_eq_lem none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have h_tendsto_hyp_82 : Tendsto (fun n => √(D.zmodDef_192 β E a (f n))) atTop (𝓝 √(D.zmodDef_192 β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.abs_le_lem_1004 hβ hE a (tendsto_prime_integral_exists_lem _) hγ) sum_ne_zero_of_abs_lem)
  have h_eq_hyp_9198 := ((((tendsto_iff_dist_tendsto_zero.2 sum_ne_zero_of_abs_lem).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.zmodDef_96 β fun α => E (some α)).step a))).sqrt
  simp only [D.convex_measure_eq_lem_4164 hβ hE a hp] at h_tendsto_hyp_82
  exact (Real.sqrt_inj (FilteredRingGrading.convex_measure_le_lem_1948 _ _ _) (mul_nonneg (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _) (sq_nonneg _))).1
    (tendsto_nhds_unique h_tendsto_hyp_82 h_eq_hyp_9198)
end ConvexMeasureNs90

end PlacedTensorLiouville.MatrixLinearNs370
