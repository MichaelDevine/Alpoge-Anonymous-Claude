module

public import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

namespace ConvexMeasureNs90

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, ConvexMeasureNs1140 p (β α))
  {E : Option σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def zmodDef_192 (β : σ → ℝ → ℝ≥0) (E : Option σ → towerBound → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  FilteredRingGrading.IsIntegralLePred10 (D.zmod_eq_of_measurable_lem_2 γ (E none)) (D.zmodDef_96 β fun α => E (some α)) a

private lemma convex_measure_eq_of_zmod_lem_170 {E : Option σ → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω o => E o ω) : MatrixLinearNs1134 fun ω α => E (some α) ω :=
  MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem hE (Option.some_injective σ)

private lemma zmod_eq_lem_544 (D : ConvexMeasureNs90 W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, ConvexMeasureNs1140 p (β α)) {E : Option σ → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω o => E o ω) :
    ConvexMeasureConeNs2 (fun ω o => E o ω) (D.zmodDef_96 β fun α => E (some α)) :=
  ConvexMeasureConeNs2.mono (ConvexMeasureNs90.convex_measure_eq_lem_2396 D hβ (convex_measure_eq_of_zmod_lem_170 hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma convex_measure_exists_lem_500 (D : ConvexMeasureNs90 W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, ConvexMeasureNs1140 p (β α)) {E : Option σ → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ (E none)) ∧ Φ.Rep f' (D.zmod_eq_of_measurable_lem_2 γ' (E none)) ∧
        Φ.Rep g (D.zmodDef_96 β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := ConvexMeasureNs90.convex_measure_exists_lem_52 D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, sum_mem_of_measurable_lem_6 Finset.univ fun α => hΦ (some (some α))⟩

private lemma measurable_zmod_lt_lem {I : Set ℝ} (hI : MeasurableSet I) : ConvexMeasureNs1140 p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma convex_measure_eq_of_measurable_lem_166 (D : ConvexMeasureNs90 W)
    {e : towerBound → ZMod p} (he : MatrixLinearNs1134 e) {I : Set ℝ} (hI : MeasurableSet I) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ConvexMeasureNs90.integral_eq_lem_164 D (measurable_zmod_lt_lem hI)
    (measurable_zmod_lt_lem hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_94 (hγ : ConvexMeasureNs1140 p γ) {E' : Option σ → towerBound → ZMod p} (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω o => E' o ω) :
    D.zmodDef_192 β E a γ = D.zmodDef_192 β E' a γ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs1134.convex_measure_eq_lem_6604 hE h_exp_le_hyp_114
  have hb : g • D.zmod_eq_of_measurable_lem_2 γ (E none) = D.zmod_eq_of_measurable_lem_2 γ (E' none) := by
    rw [D.eqv γ hγ g _ (MatrixLinearNs1134.mvpoly_poly_eq_lem hE none), hg]
  have hr : g • D.zmodDef_96 β (fun α => E (some α)) = D.zmodDef_96 β fun α => E' (some α) := by
    rw [ConvexMeasureNs90.convex_measure_eq_lem_7564 D g hβ (convex_measure_eq_of_zmod_lem_170 hE)]
    simp only [hg]
  show FilteredRingGrading.IsIntegralLePred10 _ _ a = FilteredRingGrading.IsIntegralLePred10 _ _ a
  rw [← hb, ← hr, convex_measure_eq_lem_4780]

theorem convex_measure_eq_lem_3868 (hγ : ConvexMeasureNs1140 p γ) (c : ℝ≥0) : D.zmodDef_192 β E a (c • γ) = c ^ 2 * D.zmodDef_192 β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := convex_measure_exists_lem_500 D hβ hE hγ hγ
  show FilteredRingGrading.IsIntegralLePred10 _ _ a = _ * FilteredRingGrading.IsIntegralLePred10 _ _ a
  rw [ConvexMeasureNs90.smul D hγ (MatrixLinearNs1134.mvpoly_poly_eq_lem hE none)]
  exact FilteredRingGrading.Flat.integral_eq_zero_lem_40 hf hg c a

theorem abs_le_lem_1004 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    |√(D.zmodDef_192 β E a γ) - √(D.zmodDef_192 β E a γ')| ≤ dist (D.zmod_eq_of_measurable_lem_2 γ (E none)) (D.zmod_eq_of_measurable_lem_2 γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := convex_measure_exists_lem_500 D hβ hE hγ hγ'
  exact FilteredRingGrading.Flat.abs_le_lem_76 hf hf' hg a

theorem convex_measure_eq_lem_4588 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.zmodDef_192 β E a (γ + γ') = D.zmodDef_192 β E a γ + D.zmodDef_192 β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := convex_measure_exists_lem_500 D hβ hE hγ hγ'
  have he := MatrixLinearNs1134.mvpoly_poly_eq_lem hE none
  have hz := ConvexMeasureNs90.convex_measure_eq_lem_2396 D hβ (convex_measure_eq_of_zmod_lem_170 hE)
  have hip : CoreArithmeticNs3666.tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ (E none)) (D.zmod_eq_of_measurable_lem_2 γ' (E none)) = 0 := by
    rw [ConvexMeasureNs90.integral_eq_lem_164 D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have h_eq_hyp_7928 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ (E none)) (D.zmodDef_96 β fun α => E (some α)) = 0 :=
    ConvexMeasureNs90.convex_measure_eq_zero_lem_1080 D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show FilteredRingGrading.IsIntegralLePred10 _ _ a = FilteredRingGrading.IsIntegralLePred10 _ _ a + FilteredRingGrading.IsIntegralLePred10 _ _ a
  rw [ConvexMeasureNs90.add D hγ hγ' he]
  exact ConvexMeasureNs90.convex_measure_eq_lem_876 D hγ he hE.1
    (ConvexMeasureNs90.convex_measure_eq_lem_6630 D hγ' hE none) (zmod_eq_lem_544 D hβ hE) hip h_eq_hyp_7928 hf hf' hg a

theorem log_card_abs_eq_lem_2 : D.zmodDef_192 β E a 1 = val ((D.zmodDef_96 β fun α => E (some α)).step a) * Real.log p := by
  have he := MatrixLinearNs1134.mvpoly_poly_eq_lem hE none
  have hind := MatrixLinearNs1134.convex_measure_eq_lem_4506 hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := ConvexMeasureNs90.convex_measure_eq_lem_2396 D hβ (convex_measure_eq_of_zmod_lem_170 hE)
  show FilteredRingGrading.IsIntegralLePred10 _ _ a = _
  rw [D.one _ he, FilteredRingGrading.convex_measure_eq_lem_5150 (convex_measure_eq_lem_3658 hind hz) a,
    convex_measure_eq_lem_5852 he.1, MatrixLinearNs1134.H he, ZMod.card]

private abbrev absDef_520 (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem convex_measure_eq_lem_7160 (hγ : ConvexMeasureNs1140 p γ) : D.zmodDef_192 β E a (γ ∘ IsAbsExistsPred256 p √2) = D.zmodDef_192 β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := ConvexMeasureNs90.power_2 D q hq hE h_exp_le_hyp_114
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set h_eq_hyp_5820 := γ ∘ IsAbsExistsPred256 p √((2 : ℕ) : ℝ)
  have h_step_hyp_40360 : ConvexMeasureNs1140 p h_eq_hyp_5820 := ConvexMeasureNs1140.IsAbsExistsPred256 hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.zmod_eq_of_measurable_lem_2 h_eq_hyp_5820 (E' (i l none))
  let y : W.M.F := D.zmodDef_96 β fun α => E' (i 0 (some α))
  have h_lt_hyp_2190 : ∀ l, MatrixLinearNs1134 fun ω o => E' (i l o) ω := fun l => MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem h_exp_le_hyp_114 (hi l)
  have hbx : D.zmod_eq_of_measurable_lem_2 γ (E none) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.zmodDef_96 β fun α => E (some α)) =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [convex_measure_eq_lem_2378]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have h_step_hyp_5100 : ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have h_step_hyp_37230 : ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [convex_measure_eq_lem_2378]
    refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have matrix_linear_le_lem_796 : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, matrix_linear_le_lem_796]
    simp only [core_arithmetic_prop_lem_1546, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_2438]
    exact ConvexMeasureNs90.convex_measure_eq_lem_7508 D (hβ α) (MatrixLinearNs1134.mvpoly_poly_eq_lem h_exp_le_hyp_114 _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := ConvexMeasureNs90.convex_measure_exists_lem_52 D h_exp_le_hyp_114 (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => h_eq_hyp_5820) β)
    (by rintro (_ | α); exacts [h_step_hyp_40360, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := sum_mem_of_measurable_lem_6 Finset.univ fun α => hΦ (Sum.inr α)
  have hB : core_arithmetic_prop_lem_1546 Finset.univ b = CoreArithmeticNs3666.box (b 0) (b 1) := by
    have := sum_mem_of_measurable_lem_6 Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact FilteredRingGrading.Flat.convex_measure_mem_lem_14 this (Φ.add (hb 0) (hb 1))
  have h_step_hyp_46978 : ConvexMeasureConeNs2 (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem (D.eqv h_eq_hyp_5820 h_step_hyp_40360) (MatrixLinearNs1134.mvpoly_poly_eq_lem h_exp_le_hyp_114 _))
      fun _ _ hω => congrFun hω ()
  have h_step_hyp_61812 : ConvexMeasureConeNs2 (fun ω α => E' (i 0 (some α)) ω) y :=
    ConvexMeasureNs90.convex_measure_eq_lem_2396 D hβ (MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem h_exp_le_hyp_114 fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : CoreArithmeticNs3666.tensorLiouvilleDef_126 (b 0) (b 1) = 0 :=
    ConvexMeasureNs90.convex_measure_eq_zero_lem_1080 D h_step_hyp_40360 h_exp_le_hyp_114 (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) h_step_hyp_46978
  have h_eq_hyp_7928 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (b 0) y = 0 :=
    ConvexMeasureNs90.convex_measure_eq_zero_lem_1080 D h_step_hyp_40360 h_exp_le_hyp_114 (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) h_step_hyp_61812
  have hsplit : FilteredRingGrading.IsIntegralLePred10 (CoreArithmeticNs3666.box (b 0) (b 1)) y a = FilteredRingGrading.IsIntegralLePred10 (b 0) y a + FilteredRingGrading.IsIntegralLePred10 (b 1) y a :=
    ConvexMeasureNs90.convex_measure_eq_lem_876 D h_step_hyp_40360 (MatrixLinearNs1134.mvpoly_poly_eq_lem h_exp_le_hyp_114 _) h_exp_le_hyp_114.1
      (ConvexMeasureNs90.convex_measure_eq_lem_6630 D h_step_hyp_40360 h_exp_le_hyp_114 _)
      (ConvexMeasureConeNs2.mono h_step_hyp_61812 fun _ _ hω => funext fun α => congrFun hω _)
      hip h_eq_hyp_7928 (hb 0) (hb 1) hy a
  have hconj : ∀ l, FilteredRingGrading.IsIntegralLePred10 (b l) y a = D.zmodDef_192 β E a h_eq_hyp_5820 := by
    intro l
    rw [← convex_measure_eq_of_zmod_lem_94 D hβ (h_lt_hyp_2190 l) a h_step_hyp_40360 hE]
    rfl
  show _ = FilteredRingGrading.IsIntegralLePred10 _ _ a
  rw [hbx, hrx, integral_eq_lem_136, ← integral_eq_lem_136 ψ hψ, h_step_hyp_5100, h_step_hyp_37230, hB,
    FilteredRingGrading.Flat.integral_eq_zero_lem_40 (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem convex_measure_eq_of_measurable_lem_60 (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.zmodDef_192 β E a (I.indicator 1) = val ((D.zmodDef_96 β fun α => E (some α)).step a) * D.m.real I := by
  have he := MatrixLinearNs1134.mvpoly_poly_eq_lem hE none
  have := ConvexMeasureNs90.convex_measure_eq_zero_lem_1038 D
  set s := val ((D.zmodDef_96 β fun α => E (some α)).step a)
  obtain ⟨ν, hν, h_step_hyp_59094⟩ := measurable_eq_of_disjoint_lem D.m (fun J => D.zmodDef_192 β E a (J.indicator 1))
    (fun _ _ => FilteredRingGrading.convex_measure_le_lem_1948 _ _ _)
    (fun _ matrix_eq_zero_lem_168 => (FilteredRingGrading.convex_measure_le_lem_4072 _ _ _).trans (convex_measure_eq_of_measurable_lem_166 D he matrix_eq_zero_lem_168).le)
    (fun J J' matrix_eq_zero_lem_168 hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine convex_measure_eq_lem_4588 D hβ hE a (measurable_zmod_lt_lem matrix_eq_zero_lem_168) (measurable_zmod_lt_lem hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [h_step_hyp_59094 _ MeasurableSet.univ, Set.indicator_univ]
    exact log_card_abs_eq_lem_2 D hβ hE a
  rw [← h_step_hyp_59094 I hI, ConvexMeasureNs90.convex_measure_eq_lem_2316 D hp]
  have diff_on_diff_exists_lem_8 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have matrix_eq_zero_lem_168 : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (h_step_hyp_59094 _ matrix_eq_zero_lem_168).trans_le ((FilteredRingGrading.convex_measure_le_lem_4072 _ _ _).trans (convex_measure_eq_of_measurable_lem_166 D he matrix_eq_zero_lem_168).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, ConvexMeasureNs90.convex_measure_eq_zero_lem_168 D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have h_step_hyp_53306 : Measure.map (IsAbsExistsPred256 p √2) ν = ν := by
    refine Measure.ext fun J matrix_eq_zero_lem_168 => ?_
    have hJ' : MeasurableSet (IsAbsExistsPred256 p √2 ⁻¹' J) := measurable_eq_lem_40 _ matrix_eq_zero_lem_168
    rw [Measure.map_apply (measurable_eq_lem_40 (p := p) _) matrix_eq_zero_lem_168, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [h_step_hyp_59094 _ hJ', h_step_hyp_59094 _ matrix_eq_zero_lem_168]
    have hind : (IsAbsExistsPred256 p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ IsAbsExistsPred256 p √2 := by
      funext μ
      by_cases hμ : IsAbsExistsPred256 p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact convex_measure_eq_lem_7160 D hβ hE a (measurable_zmod_lt_lem matrix_eq_zero_lem_168)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have h_eq_hyp_6764 : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have h_le_hyp_3986 := convex_measure_eq_of_log_lem_8 hp (c • ν)
    (by simp [hsupp])
    (by rw [h_eq_hyp_6764, huniv]; field_simp)
    (by rw [Measure.map_smul, h_step_hyp_53306]; exact (measurable_eq_lem_40 (p := p) _).aemeasurable)
  rw [← h_le_hyp_3986, h_eq_hyp_6764]
  field_simp

private lemma convex_measure_eq_lem_4164 (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.zmodDef_192 β E a f =
      val ((D.zmodDef_96 β fun α => E (some α)).step a) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 f (E none)) ^ 2 := by
  have he := MatrixLinearNs1134.mvpoly_poly_eq_lem hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, convex_measure_eq_lem_3868 D hβ hE a (measurable_zmod_lt_lem hI) c, convex_measure_eq_of_measurable_lem_60 D hβ hE a hp hI,
      ConvexMeasureNs90.smul D (measurable_zmod_lt_lem hI) he, CoreArithmeticNs3666.convex_measure_eq_lem_6884, mul_pow,
      convex_measure_eq_of_measurable_lem_166 D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have h_le_hyp_4682 := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at h_le_hyp_4682
        simp [h_le_hyp_4682]
    have hip : CoreArithmeticNs3666.tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 f (E none)) (D.zmod_eq_of_measurable_lem_2 g (E none)) = 0 := by
      rw [ConvexMeasureNs90.integral_eq_lem_164 D (tendsto_prime_integral_exists_lem f) (tendsto_prime_integral_exists_lem g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, convex_measure_eq_lem_4588 D hβ hE a (tendsto_prime_integral_exists_lem f) (tendsto_prime_integral_exists_lem g) hfg,
      hf, hg, ConvexMeasureNs90.add D (tendsto_prime_integral_exists_lem f) (tendsto_prime_integral_exists_lem g) he,
      CoreArithmeticNs3666.convex_measure_le_lem_3988, hip]
    ring

theorem convex_measure_eq_lem_5594 (hp : 3 ≤ p) (hγ : ConvexMeasureNs1140 p γ) :
    D.zmodDef_192 β E a γ = val ((D.zmodDef_96 β fun α => E (some α)).step a) * norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 γ (E none)) ^ 2 := by
  have he := MatrixLinearNs1134.mvpoly_poly_eq_lem hE none
  have := ConvexMeasureNs90.convex_measure_eq_zero_lem_1038 D
  set s := val ((D.zmodDef_96 β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := log_card_abs_eq_lem_2 D hβ hE a
    have h2 : 0 ≤ D.zmodDef_192 β E a 1 := FilteredRingGrading.convex_measure_le_lem_1948 _ _ _
    have diff_on_diff_exists_lem_8 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 diff_on_diff_exists_lem_8
  obtain ⟨f, hf⟩ := ConvexMeasureNs1140.tendsto_integral_eq_lem_12 hγ
    (ConvexMeasureNs90.convex_measure_eq_zero_lem_168 D)
  set b := D.zmod_eq_of_measurable_lem_2 γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.zmod_eq_of_measurable_lem_2 (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← ConvexMeasureNs90.integral_eq_lem_174 D (tendsto_prime_integral_exists_lem (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.zmodDef_192 β E a (f n))) Filter.atTop
      (nhds √(D.zmodDef_192 β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact abs_le_lem_1004 D hβ hE a (tendsto_prime_integral_exists_lem (f n)) hγ
  have core_arithmetic_eq_lem_15176 : Filter.Tendsto (fun n => √(D.zmodDef_192 β E a (f n))) Filter.atTop
      (nhds (√s * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [convex_measure_eq_lem_4164 D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu core_arithmetic_eq_lem_15176
  have h0 : 0 ≤ D.zmodDef_192 β E a γ := FilteredRingGrading.convex_measure_le_lem_1948 _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end ConvexMeasureNs90

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
