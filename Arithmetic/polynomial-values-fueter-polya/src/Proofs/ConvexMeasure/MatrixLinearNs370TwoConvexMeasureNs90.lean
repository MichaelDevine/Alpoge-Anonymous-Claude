module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSumMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs524
variable {p : ℕ} [Fact p.Prime]

structure ConvexMeasureNs90 (W : primeZmodDef_40 p) where
  zmod_eq_of_measurable_lem_2 : (ℝ → ℝ≥0) → (towerBound → ZMod p) → W.M.F
  eqv : ∀ γ, ConvexMeasureNs1140 p γ → Eqv (zmod_eq_of_measurable_lem_2 γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → ConvexMeasureNs198 p W.M
  matrix_linear_eq_lem_6890 : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, ConvexMeasureNs1140 p γ → d ≠ 0 → (B ι).F γ d = zmod_eq_of_measurable_lem_2 γ (sum_eq_lem_32 p ι d)
  one : ∀ e, MatrixLinearNs1134 e → zmod_eq_of_measurable_lem_2 1 e = IsMvpolyPolyIdealEqZeroPred12 W e
  prop_fld_2194 : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodEqZeroPred6 ι i φ) ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 p ι i)

private theorem convex_measure_eq_lem_670 {Γ : Type} [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem convex_measure_ne_zero_lem_100 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : primeZmodDef_40 p}
theorem convex_measure_eq_lem_3700 [W.IsDense] : Nonempty (ConvexMeasureNs90 W) := ⟨{
  zmod_eq_of_measurable_lem_2 γ := IsConvexMeasureIffPred24 (sum_eq_lem_32 p (.refl ℕ) (e p 0)) ((convex_measure_nonempty_lem_14 W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (convex_measure_eq_lem_4758 (lin_indep_zmod_eq_lem_10 (convex_measure_ne_zero_lem_100 0)) (convex_measure_eq_lem_5438 hγ (convex_measure_ne_zero_lem_100 0))).1
  m := (convex_measure_nonempty_lem_14 W (.refl ℕ)).m
  B := convex_measure_nonempty_lem_14 W
  matrix_linear_eq_lem_6890 ι := convex_measure_eq_lem_3048 W ι _
  link ι _ _ hγ hd := convex_measure_eq_lem_1936 hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := convex_measure_eq_lem_670 (lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_100 0)) hE
    rw [convex_measure_exists_lem_258 (convex_measure_eq_lem_5438 convex_measure_eq_lem_5646 (convex_measure_ne_zero_lem_100 0)), convex_measure_ne_zero_lem_194 (convex_measure_ne_zero_lem_100 0), convex_measure_eq_lem_5350 g (matrix_linear_eq_lem_1866 _)]
  prop_fld_2194 _ _ _ h h₀ := convex_measure_eq_lem_4720 h₀ (matrix_linear_iff_lem_1176.2 h) }⟩

namespace ConvexMeasureNs90
variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
  {e e' : towerBound → ZMod p}

section WittSubspaceNs1084
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem convex_measure_eq_lem_4678 (ι : ℕ ↪ ℕ) (g : convexMeasureDef_312) (hγ : ConvexMeasureNs1140 p γ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.zmod_eq_of_measurable_lem_2 γ (convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι d)) := by
  rw [ConvexMeasureNs198.convex_measure_eq_lem_6484, D.link ι γ d hγ hd, D.eqv γ hγ g _ (lin_indep_zmod_eq_lem_10 hd)]
omit [W.IsDense] in
private theorem coprime_eq_lem (he : MatrixLinearNs1134 e) : ∃ B : ConvexMeasureNs198 p W.M, B.m = D.m ∧ ∀ {γ}, ConvexMeasureNs1140 p γ →
    D.zmod_eq_of_measurable_lem_2 γ e = B.F γ (PlacedTensorLiouville.MatrixLinearNs370.e p 0) := by
  obtain ⟨g, rfl⟩ := convex_measure_eq_lem_670 (lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_100 0)) he
  exact ⟨(D.B _).move g, D.matrix_linear_eq_lem_6890 _, fun hγ => (D.convex_measure_eq_lem_4678 _ g hγ (convex_measure_ne_zero_lem_100 0)).symm⟩
omit [W.IsDense] in
private theorem zmod_ne_zero_lem_2 {φ : PolynomialRingsNs232 p} (h₀ : φ ≠ 0) {n : ℕ} (hn : ConvexMeasureNs78 (Finset.range n) φ) :
    (D.B ι).H 1 φ = IsMatrixLinearIffPred128 W ι (Finset.range n) φ := D.prop_fld_2194 ι φ n (matrix_linear_iff_lem_1176.1 hn) h₀

private theorem convex_measure_prop_lem_642 {I : Finset CombinatoricsGraphNs16} (hI : ∀ l, val_iff_lem_8 p (ι l) ∉ I) {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) :
    (D.B ι).ConvexMeasureNs1268 y := by
  refine (D.B ι).convex_measure_prop_lem_204 (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d convex_measure_eq_lem_5646 hd, D.one _ (lin_indep_zmod_eq_lem_10 hd), convex_measure_eq_lem_500, convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_prop_lem_12 fun l _ => hI l)
      (convex_measure_eq_lem_3042 (matrix_linear_eq_lem_1866 d)) (matrix_linear_eq_of_supp_lem_22 subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (matrix_linear_eventually_lem_16 hφ).exists
    rw [D.zmod_ne_zero_lem_2 hφ.1 hn, convex_measure_eq_lem_500,
      convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_prop_lem_12 fun l _ => hI l) (matrix_linear_eq_lem_6498 _ φ) (matrix_linear_eq_lem_12910 _ φ) hy]
private theorem convex_measure_eq_lem_1430 (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : ConvexMeasureConeNs18 y) : (D.B ι).ConvexMeasureNs1268 y :=
  D.convex_measure_prop_lem_642 (I := ∅) (by simp) fun g _ _ _ => hy g

private def suppCoeffDef {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] ArtinGaloisStruct14 p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end WittSubspaceNs1084

private theorem integrable_prime_eq_zero_lem_2 : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.matrix_linear_eq_lem_6890 (.refl ℕ)]
  exact (D.B _).convex_measure_eq_zero_lem_168

include hγ
theorem convex_measure_eq_lem_1910 : ConvexMeasureStruct116 (D.zmod_eq_of_measurable_lem_2 γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := convex_measure_eq_lem_670 (lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_100 0)) hE
  rw [← D.convex_measure_eq_lem_4678 _ g hγ (convex_measure_ne_zero_lem_100 0), ConvexMeasureNs198.convex_measure_eq_lem_6484]
  refine ConvexMeasureConeNs14.g (fun y hy => ?_) g
  rw [convex_measure_eq_lem_500, ((D.convex_measure_eq_lem_1430 _ hy).convex_measure_ne_zero_lem_166 hγ).1 _ (convex_measure_ne_zero_lem_100 0)]⟩
theorem tensor_liouville_prop_lem_2 (he : MatrixLinearNs1134 e) {c : ZMod p} (hc : c ≠ 0) : D.zmod_eq_of_measurable_lem_2 γ (fun ω => c * e ω) = D.zmod_eq_of_measurable_lem_2 γ e := by
  obtain ⟨g, rfl⟩ := convex_measure_eq_lem_670 (lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_100 0)) he
  rw [← D.convex_measure_eq_lem_4678 _ g hγ (convex_measure_ne_zero_lem_100 0), ← ConvexMeasureNs198.convex_measure_ne_zero_of_zmod_lem_2 _ hγ hc, D.convex_measure_eq_lem_4678 _ g hγ (smul_ne_zero hc (convex_measure_ne_zero_lem_100 0)), norm_eq_lem_112]
  rfl
theorem smul (he : MatrixLinearNs1134 e) (c : ℝ≥0) : D.zmod_eq_of_measurable_lem_2 (c • γ) e = c • D.zmod_eq_of_measurable_lem_2 γ e := by
  obtain ⟨B, -, hB⟩ := D.coprime_eq_lem he
  rw [hB hγ, hB (hγ.smul c), B.convex_measure_eq_lem_2454 hγ c (convex_measure_ne_zero_lem_100 0)]
section Two
include hγ'
theorem add (he : MatrixLinearNs1134 e) : D.zmod_eq_of_measurable_lem_2 (γ + γ') e = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e := by
  obtain ⟨B, -, hB⟩ := D.coprime_eq_lem he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.convex_measure_eq_lem_6122 hγ hγ' (convex_measure_ne_zero_lem_100 0)]
theorem integral_eq_lem_164 (he : MatrixLinearNs1134 e) : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) (D.zmod_eq_of_measurable_lem_2 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.coprime_eq_lem he
  rw [hB hγ, hB hγ', B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ' (convex_measure_ne_zero_lem_100 0), hm]
theorem congr (he : MatrixLinearNs1134 e) (h : γ =ᵐ[D.m] γ') : D.zmod_eq_of_measurable_lem_2 γ e = D.zmod_eq_of_measurable_lem_2 γ' e := by
  obtain ⟨B, hm, hB⟩ := D.coprime_eq_lem he
  rw [hB hγ, hB hγ', B.convex_measure_eq_zero_lem_586 hγ hγ' (hm ▸ h) (convex_measure_ne_zero_lem_100 0)]
omit hγ' in
private theorem convex_measure_eq_lem_5070 : Le (D.zmod_eq_of_measurable_lem_2 γ) (D.zmod_eq_of_measurable_lem_2 γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_670 (matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := .refl ℕ) lin_indep_zmod_eq_lem_4) hE
  obtain ⟨rfl, rfl⟩ : convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (PlacedTensorLiouville.MatrixLinearNs370.e p 0)) = E ∧ convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (PlacedTensorLiouville.MatrixLinearNs370.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : PlacedTensorLiouville.MatrixLinearNs370.e p 0 + PlacedTensorLiouville.MatrixLinearNs370.e p 1 ≠ 0 := fun h => by simpa [PlacedTensorLiouville.MatrixLinearNs370.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).convex_measure_eq_of_lin_indep_zmod_lem_2 hγ lin_indep_zmod_eq_lem_4
  rwa [D.convex_measure_eq_lem_4678 _ g hγ (convex_measure_ne_zero_lem_100 0), D.convex_measure_eq_lem_4678 _ g hγ (convex_measure_ne_zero_lem_100 1), D.convex_measure_eq_lem_4678 _ g hγ ne, zmod_eq_lem_1160] at this
private theorem convex_measure_eq_lem_40 (he : MatrixLinearNs1134 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 (γ' - γ) e = D.zmod_eq_of_measurable_lem_2 γ' e := by
  rw [← D.add hγ (hγ'.core_arithmetic_prop_lem_12 hγ.1) he]
  exact D.congr (hγ.add (hγ'.core_arithmetic_prop_lem_12 hγ.1)) hγ' he (D.integrable_prime_eq_zero_lem_2.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.zmod_eq_of_measurable_lem_2 γ) (D.zmod_eq_of_measurable_lem_2 γ') := by
  refine val_iff_lem.2 (convex_measure_iff_lem_148.2 fun E' h_exp_le_hyp_114 => ?_)
  rw [← D.convex_measure_eq_lem_40 hγ hγ' h_exp_le_hyp_114 h]
  exact ConvexMeasureNs250.box (D.convex_measure_eq_lem_1910 hγ) ((D.eqv γ hγ).polynomial_rings_exists_lem h_exp_le_hyp_114) ((D.eqv _ (hγ'.core_arithmetic_prop_lem_12 hγ.1)).polynomial_rings_exists_lem h_exp_le_hyp_114)
    (convex_measure_iff_lem_148.1 (val_iff_lem.1 (D.convex_measure_eq_lem_5070 hγ)) E' h_exp_le_hyp_114)
end Two
theorem mass_2 (he : MatrixLinearNs1134 e) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W e) (D.zmod_eq_of_measurable_lem_2 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.integral_eq_lem_164 convex_measure_eq_lem_5646 hγ he
omit hγ in
private theorem convex_measure_le_lem_130 (he : MatrixLinearNs1134 e) (ϱ : ℝ≥0) : D.zmod_eq_of_measurable_lem_2 (fun _ => ϱ) e = ϱ • IsMvpolyPolyIdealEqZeroPred12 W e := by
  rw [← D.one e he, ← D.smul convex_measure_eq_lem_5646 he]
  exact congrArg (D.zmod_eq_of_measurable_lem_2 · e) (funext fun _ => (mul_one ϱ).symm)
theorem abs_eq_lem_1510 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.zmod_eq_of_measurable_lem_2 γ) fun e => ϱ • IsMvpolyPolyIdealEqZeroPred12 W e := fun E E' hE => by
  beta_reduce
  rw [← D.convex_measure_le_lem_130 (convex_measure_iff_lem_102.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem mvpoly_poly_eq_lem_20 (he : MatrixLinearNs1134 e) : D.zmod_eq_of_measurable_lem_2 0 e = 0 := (D.convex_measure_le_lem_130 he 0).trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _)
theorem log_eq_zero_lem_28 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_100 (p := p) 0)
  have mass := D.mass_2 convex_measure_eq_lem_5646 he
  rw [D.one _ he, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5852 he.1, he.H, ZMod.card] at mass
  exact ⟨D.matrix_linear_eq_lem_6890 (.refl ℕ) ▸ inferInstance, D.integrable_prime_eq_zero_lem_2, by simpa using mass.symm⟩

private theorem convex_measure_eq_lem_336 {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun α => c • u α := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons a l ih => exact (convex_measure_eq_lem_5054 c (u a) _).trans (congrArg _ ih)
private theorem convex_measure_eq_zero_lem_840 {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : core_arithmetic_prop_lem_1546 s u = 0 := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (core_arithmetic_prop_lem_1546 s u), convex_measure_eq_lem_336, core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), CoreArithmeticNs3666.convex_measure_eq_zero_lem_2])
private theorem convex_measure_eq_lem_1656 {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    core_arithmetic_prop_lem_1546 Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), convex_measure_eq_lem_5106 (abs_exists_lem_396 (u α) 0) (Finset.notMem_erase α _),
    convex_measure_eq_zero_lem_840 fun β hβ => h β (Finset.ne_of_mem_erase hβ), convex_measure_eq_lem_2852]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem abs_exists_lem_500 (he : MatrixLinearNs1134 e) : ConvexMeasureConeNs22 {x | ∃ γ, ConvexMeasureNs1140 p γ ∧ x = D.zmod_eq_of_measurable_lem_2 γ e} where
  zero := ⟨0, .const 0, (D.mvpoly_poly_eq_lem_20 he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem core_arithmetic_eq_lem_10506 (he : MatrixLinearNs1134 e) {γ₀ γ γ'} (h_step_hyp_46566 : ConvexMeasureNs1140 p γ₀) (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ₀ e) (D.zmod_eq_of_measurable_lem_2 (γ + γ') e) = tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ₀ e) (D.zmod_eq_of_measurable_lem_2 γ e) + tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ₀ e) (D.zmod_eq_of_measurable_lem_2 γ' e) := by
  obtain ⟨B, -, hB⟩ := D.coprime_eq_lem he
  obtain ⟨𝒦, flat, mem, -⟩ := B.convex_measure_mem_lem_68 (fun _ : Unit => PlacedTensorLiouville.MatrixLinearNs370.e p 0) (fun _ => IsZmodEventuallyPred p 0)
    (fun _ => (matrix_linear_ne_lem_126 0).matrix_linear_eq_lem_8790 fun h => by simpa [IsZmodEventuallyPred] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [PlacedTensorLiouville.MatrixLinearNs370.e, IsZmodEventuallyPred]
  rw [D.add hγ hγ' he, hB h_step_hyp_46566, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () h_step_hyp_46566).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ γ α, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, ConvexMeasureNs1140 p (γ α)) ∧ x = core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α) := by
  obtain ⟨deriv_norm_eventually_lem, indep⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) (hγ' : ∀ α, ConvexMeasureNs1140 p (γ' α)) =>
    sum_eq_lem_2354 indep IsConvexMeasureExistsPred82.symm (fun α => D.abs_exists_lem_500 (deriv_norm_eventually_lem α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.convex_measure_eq_lem_1910 hγ).coreArithmeticDef_824 _ (deriv_norm_eventually_lem α), (D.eqv γ hγ).polynomial_rings_exists_lem (deriv_norm_eventually_lem α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (closed_abs_eq_lem_2 Z).1.zero (closed_abs_eq_lem_2 Z).1.zero
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, ConvexMeasureNs1140 p (γ α)) → (∀ α, ConvexMeasureNs1140 p (γ' α)) →
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ⊞₂ (core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ' α) (E α)) =
        core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (deriv_norm_eventually_lem _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (convex_measure_eq_zero_lem_840 fun α _ => D.mvpoly_poly_eq_lem_20 (deriv_norm_eventually_lem α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [convex_measure_eq_lem_336, D.smul (hγ _) (deriv_norm_eventually_lem _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, h_step_hyp_46566, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ h_step_hyp_46566 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ h_step_hyp_46566 hγ).2.2.1,
      (prod γ₀ γ' h_step_hyp_46566 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.core_arithmetic_eq_lem_10506 (deriv_norm_eventually_lem α) (h_step_hyp_46566 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [convex_measure_eq_lem_1656 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.mvpoly_poly_eq_lem_20 (deriv_norm_eventually_lem β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α _ =>
      ((D.eqv _ (hγ α)).polynomial_rings_exists_lem (deriv_norm_eventually_lem α)).mono fun _ _ h => congrFun h α⟩

private theorem convex_measure_eq_lem_4866 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ} (hγ : ConvexMeasureNs1140 p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have IsCombinatoricsGraphLtPred14 := (ConvexMeasureNs1140.const (p := p) ϱ).core_arithmetic_prop_lem_12 hγ.1
  have sum := hγ.add IsCombinatoricsGraphLtPred14
  have all := (convex_measure_eq_lem_5646 (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.convex_measure_eq_zero_lem_168).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem all all hφ, B.lin_indep_integral_zmod_eq_zero_lem sum sum hφ, B.lin_indep_integral_zmod_eq_zero_lem all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.convex_measure_mem_lem_68 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have matrix_linear_eq_lem_3368 : B.F _ d ⊞₂ B.H _ φ = 0 := B.matrix_linear_eq_lem_3368 IsCombinatoricsGraphLtPred14 hφ (hd ▸ one_ne_zero)
  rw [← B.convex_measure_ne_zero_lem_106 convex_measure_eq_lem_5646 ϱ hφ, congr, B.integral_ne_zero_lem hγ IsCombinatoricsGraphLtPred14 hφ,
    flat.convex_measure_eq_lem_18 (mem _ () hγ).2 (mem _ () IsCombinatoricsGraphLtPred14).2 (mem _ () IsCombinatoricsGraphLtPred14).1, convex_measure_eq_lem_5090 (B.H _ φ) (B.F _ d), matrix_linear_eq_lem_3368,
    convex_measure_eq_lem_2852]

omit [W.IsDense] in
private theorem polynomial_rings_eq_lem_2502 {n : ℕ} {φ : PolynomialRingsNs232 p} (hn : ConvexMeasureNs78 (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, IsSuppSubsetPred2 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => matrix_linear_exists_lem_12 fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem sum_zmod_eq_zero_lem_2 {n : ℕ} {E : Fin n → towerBound → ZMod p} (φ : PolynomialRingsNs232 p)
    {Z : towerBound → hyp (Finset.range n) φ → ZMod p} (IsConvexMeasureExistsPred82 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : IsMvpolyPolyIdealEqZeroPred12 W Z =
      IsMvpolyPolyIdealEqZeroPred12 W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, IsSuppSubsetPred2 p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine convex_measure_eq_lem_5488 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, suppCoeffDef Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [suppCoeffDef, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_step_hyp_6684 : IsSuppSubsetPred2 p n (suppCoeffDef Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [suppCoeffDef, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [IsConvexMeasureExistsPred82, val] using congrFun h ⟨_, h_step_hyp_6684, by simpa only [apply _ h_step_hyp_6684, val] using a.2⟩

theorem sum_zmod_ne_zero_lem_4 {n : ℕ} {B : WittSubspaceNs122} {E : Fin n → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : ConvexMeasureNs198 p W.M, B'.m = D.m ∧
      (∀ γ (d : ArtinGaloisStruct14 p), ConvexMeasureNs1140 p γ → d ≠ 0 → IsSuppSubsetPred2 p n d → B'.F γ d = D.zmod_eq_of_measurable_lem_2 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : PolynomialRingsNs232 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        IsMvpolyPolyIdealEqZeroPred12 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.mvpoly_poly_eq_lem_14 W) ∧
      ∀ γ (φ : PolynomialRingsNs232 p), ConvexMeasureNs1140 p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        ConvexMeasureConeNs14 (B'.H γ φ) ∧ B.ArtinGaloisNs2186 (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := matrix_le_of_card_lem_4 (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : ArtinGaloisStruct14 p), ConvexMeasureNs1140 p γ → d ≠ 0 → IsSuppSubsetPred2 p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.zmod_eq_of_measurable_lem_2 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.convex_measure_eq_lem_4678 _ g hγ hd, hg d hn]
  have hH : ∀ φ : PolynomialRingsNs232 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      IsMvpolyPolyIdealEqZeroPred12 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.mvpoly_poly_eq_lem_14 W := fun φ hn h₀ => by
    rw [ConvexMeasureNs198.convex_measure_eq_lem_2322, D.zmod_ne_zero_lem_2 h₀ (matrix_linear_iff_lem_1176.2 hn), matrix_linear_eq_lem_9850, neg]
    exact congrArg (· ⊞₂ _) (sum_zmod_eq_zero_lem_2 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.matrix_linear_eq_lem_6890 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [ConvexMeasureNs198.convex_measure_eq_lem_2322]
    refine ConvexMeasureConeNs14.g (fun y hy => ?_) g
    rw [convex_measure_eq_lem_500, ((D.convex_measure_eq_lem_1430 _ hy).convex_measure_ne_zero_lem_166 hγ).2.1 φ ((matrix_linear_iff_lem_1176.2 hn).matrix_linear_eq_lem_8790 h₀)]
  · obtain ⟨ϱ, h_lt_hyp_82⟩ := hγ.2
    obtain ⟨d, h_step_hyp_6684, hd⟩ := polynomial_rings_eq_lem_2502 (matrix_linear_iff_lem_1176.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have IsCombinatoricsGraphLtPred14 := (ConvexMeasureNs1140.const (p := p) ϱ).core_arithmetic_prop_lem_12 hγ.1
    have on : ∀ {Γ : Type} {Z : towerBound → Γ}, IsConvexMeasureEqPred184 Z (fun ω α => E α ω) → B.IsConvexMeasureLePred136 Z := fun h =>
      hB.ge.trans (convex_measure_le_lem_230 h)
    have sum : ∀ {ω ω' : towerBound} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [convex_measure_eq_lem_4866 _ hγ (fun μ hμ => h_lt_hyp_82 ⟨μ, hμ, rfl⟩) ((matrix_linear_iff_lem_1176.2 hn).matrix_linear_eq_lem_8790 h₀) hd, hH φ hn h₀, hF _ d IsCombinatoricsGraphLtPred14 d₀ h_step_hyp_6684]
    refine (closed_abs_eq_lem_8 B).1.box _ ((closed_abs_eq_lem_8 B).1.smul ϱ _ ((closed_abs_eq_lem_8 B).1.box _ ?_ _ B.matrix_linear_eq_lem_3086.2)) _ ?_
    · exact (convex_measure_eq_lem_6708 (hE.1.convex_measure_eq_lem_7476 fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ IsCombinatoricsGraphLtPred14).polynomial_rings_exists_lem (hg d h_step_hyp_6684 ▸ (lin_indep_zmod_eq_lem_10 d₀).convex_measure_eq_lem_1760 g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_486 (ι : ℕ ↪ ℕ) (d d' : ArtinGaloisStruct14 p) (v : OnePoint (ZMod p)) :
    sum_eq_lem_32 p ι (absZmodDef_44 p d d' v) = absZmodDef_14 (sum_eq_lem_32 p ι d) (sum_eq_lem_32 p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [absZmodDef_44, absZmodDef_14, zmod_eq_lem_1160, norm_eq_lem_112, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem abs_ne_zero_of_zmod_lem (v : OnePoint (ZMod p)) : absZmodDef_44 p (PlacedTensorLiouville.MatrixLinearNs370.e p 0) (PlacedTensorLiouville.MatrixLinearNs370.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact convex_measure_ne_zero_lem_100 1
  | coe s => exact fun h => by simpa [absZmodDef_44, PlacedTensorLiouville.MatrixLinearNs370.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem convex_measure_prop_lem_172 {Γ Δ : Type} [Fintype Γ] {E E' : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (h : Indep E Z) (h' : Indep E' Z) : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 E Z) (mvpoly_poly_eq_lem_28 E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, h_exp_le_hyp_114.2]

theorem convex_measure_eq_of_zmod_lem_48 {Δ : Type} {Z : towerBound → Δ} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 e e') Z) {γ} (hγ : ConvexMeasureNs1140 p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s) :
    zmodDef_6 p N (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v) ⊞₂ y v) s =
      zmodDef_6 p N (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s ⊞₂ zmodDef_6 p N y s := by
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (inj_eventually_lem (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have log_eventually_lem_8 : ∀ l, val_iff_lem_8 p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have deriv_norm_eventually_lem := matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := ι) (lin_indep_zmod_eq_lem_4 (p := p))
  have dep : DependsOn (mvpoly_poly_eq_lem_28 (sum_eq_lem_32 p ι (PlacedTensorLiouville.MatrixLinearNs370.e p 0)) (sum_eq_lem_32 p ι (PlacedTensorLiouville.MatrixLinearNs370.e p 1))) (core_arithmetic_le_lem_6 p ι {0, 1} : Set CombinatoricsGraphNs16) :=
    fun _ _ h => Prod.ext (matrix_linear_prop_of_supp_lem (Finsupp.support_single_subset.trans (by simp)) h)
      (matrix_linear_prop_of_supp_lem (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (deriv_norm_eventually_lem.1.mvpoly_poly_eq_lem_28 ⟨I, hI⟩) (he.1.mvpoly_poly_eq_lem_28 ⟨I, hI⟩)
    (convex_measure_prop_lem_172 deriv_norm_eventually_lem he (convex_measure_prop_of_disjoint_lem_2 dep hI (disjoint_prop_lem_12 fun l _ => log_eventually_lem_8 l)) IsConvexMeasureExistsPred82)
  obtain ⟨rfl, rfl, fix⟩ : convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι (PlacedTensorLiouville.MatrixLinearNs370.e p 0)) = e ∧ convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι (PlacedTensorLiouville.MatrixLinearNs370.e p 1)) = e' ∧ convex_measure_eq_lem_1760 g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (absZmodDef_44 p (PlacedTensorLiouville.MatrixLinearNs370.e p 0) (PlacedTensorLiouville.MatrixLinearNs370.e p 1) v) =
      D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 (convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι (PlacedTensorLiouville.MatrixLinearNs370.e p 0))) (convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι (PlacedTensorLiouville.MatrixLinearNs370.e p 1))) v) := fun v => by
    rw [← ConvexMeasureNs198.convex_measure_eq_lem_6484, D.convex_measure_eq_lem_4678 ι g hγ (abs_ne_zero_of_zmod_lem v), convex_measure_eq_of_zmod_lem_486]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).convex_measure_eq_of_zmod_lem_48 lin_indep_zmod_eq_lem_4 hγ N y (fun v core_arithmetic_eq_lem_15176 => D.convex_measure_prop_lem_642 log_eventually_lem_8 ((hy v core_arithmetic_eq_lem_15176).convex_measure_prop_lem_1182 hI)) s).1
  simp only [convex_measure_eq_lem_3814, abs_mem_of_zmod_lem_2, line] at this
  rwa [convex_measure_eq_lem_7684 N (fun v core_arithmetic_eq_lem_15176 => hy v core_arithmetic_eq_lem_15176 g fix), convex_measure_eq_lem_7684 N fun v core_arithmetic_eq_lem_15176 => congrArg (_ ⊞₂ ·) (hy v core_arithmetic_eq_lem_15176 g fix)] at this
end ConvexMeasureNs90

end PlacedTensorLiouville.MatrixLinearNs370
