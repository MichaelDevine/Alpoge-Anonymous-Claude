module

public import Proofs.ConvexMeasure.ConvexMeasureNs198CoeffSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (convex_measure_eq_lem_6122 convex_measure_eq_zero_lem_586 convex_measure_eq_lem_2454 convex_measure_ne_zero_of_zmod_lem_2 ConvexMeasureNs1268 convex_measure_eq_of_lin_indep_zmod_lem_2)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (convex_measure_prop_lem_204 convex_measure_eq_zero_lem_168)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198.ConvexMeasureNs1268
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198.ConvexMeasureNs1268 (convex_measure_ne_zero_lem_166)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198.ConvexMeasureNs1268
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (Eqv IsConvexMeasureEqPred184 CombinatoricsGraphNs454 ConvexMeasureConeNs18 ConvexMeasureConeNs22 Le)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs250 ConvexMeasureStruct116 sum_eq_lem_2354 ConvexMeasureNs752 core_arithmetic_prop_lem_1546 closed_abs_eq_lem_8)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (conj' convex_measure_eq_lem_2236 convex_measure_le_lem_230 convex_measure_prop_lem_796 absZmodDef_14 IsZmodLePred12)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_1964 convex_measure_eq_lem_5852 card_abs_prod_le_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (combinatorics_graph_eq_lem_380 convex_measure_eq_lem_4042)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mono)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14 (g)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs250
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs250 (box)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs250
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Renaming
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Renaming (combinatorics_graph_eq_of_disjoint_lem_20)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Renaming
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.ConvexMeasureNs210
export _root_.PlacedTensorLiouville.ConvexMeasureNs210 (IsDense)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.ConvexMeasureNs210
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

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

variable {W : primeZmodDef_40 p}

private theorem convex_measure_ne_zero_lem_176 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem convex_measure_le_lem_1476 (g : convexMeasureDef_312) (x y : W.M.F) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (g • x) (g • y) = CoreArithmeticNs3666.tensorLiouvilleDef_126 x y :=
  ConvexMeasureNs826.convex_measure_eq_lem_7356 _ (W.prop_fld_1460 g Unit) x y

private theorem convex_measure_eq_lem_6570 {Γ : Type} [Fintype Γ] {E E' : towerBound → Γ}
    (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem convex_measure_eq_of_zmod_lem_540 {E : towerBound → ZMod p} (hE : MatrixLinearNs1134 E) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (e p 0)) = E :=
  convex_measure_eq_lem_6570 (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_176 0)) hE

private theorem convex_measure_eq_lem_1174 (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (ι : ℕ ↪ ℕ) {d : ArtinGaloisStruct14 p}
    (hd : d ≠ 0) (g : convexMeasureDef_312) :
    D.zmod_eq_of_measurable_lem_2 γ (convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι d)) = ((D.B ι).move g).F γ d := by
  rw [ConvexMeasureNs198.convex_measure_eq_lem_6484, D.link ι γ d hγ hd, D.eqv γ hγ g _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd)]

private theorem convex_measure_eq_of_zmod_lem_208 (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {E : towerBound → ZMod p} {g : convexMeasureDef_312}
    (hg : convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (e p 0)) = E) :
    D.zmod_eq_of_measurable_lem_2 γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, convex_measure_eq_lem_1174 D hγ _ (convex_measure_ne_zero_lem_176 0)]

private theorem convex_measure_prop_lem_1386 [ConvexMeasureNs210.IsDense W] (D : ConvexMeasureNs90 W) {ι : ℕ ↪ ℕ} {I : Finset CombinatoricsGraphNs16}
    (hι : ∀ l, val_iff_lem_8 p (ι l) ∉ I) {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) : (D.B ι).ConvexMeasureNs1268 y := by
  refine ConvexMeasureNs198.convex_measure_prop_lem_204 (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d ConvexMeasureNs524.convex_measure_eq_lem_5646 hd, D.one _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd), convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_of_disjoint_lem_2 (ConvexMeasureNs524.disjoint_prop_lem_12 fun l _ => hι l)
      (convex_measure_eq_lem_1964.coreArithmeticDef_824 _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd)) (ConvexMeasureNs524.matrix_linear_eq_of_supp_lem_22 subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.prop_fld_2194 ι φ i (fun l hl => hi l hl) hφ.1, convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_of_disjoint_lem_2 (ConvexMeasureNs524.disjoint_prop_lem_12 fun l _ => hι l)
      (ConvexMeasureNs524.matrix_linear_eq_lem_6498 (Finset.range i) φ) (ConvexMeasureNs524.matrix_linear_eq_lem_12910 _ _) hy).ge

private theorem convex_measure_prop_lem_1474 [W.IsDense] (D : ConvexMeasureNs90 W) {y : W.M.F} (hy : ConvexMeasureConeNs18 y) :
    (D.B (.refl ℕ)).ConvexMeasureNs1268 y :=
  convex_measure_prop_lem_1386 D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem convex_measure_prop_of_zmod_lem_144 [W.IsDense] (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
    {E : towerBound → ZMod p} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (D.zmod_eq_of_measurable_lem_2 γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_540 hE
  have hK := convex_measure_prop_lem_1474 D hy
  rw [convex_measure_eq_of_zmod_lem_208 D hγ hg, ConvexMeasureNs198.convex_measure_eq_lem_6484, ← hy g, convex_measure_le_lem_1476, CoreArithmeticNs3666.convex_measure_eq_lem_500,
    (ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 hK hγ).1 (e p 0) (convex_measure_ne_zero_lem_176 0)]

private theorem convex_measure_eq_of_zmod_lem_374 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : ArtinGaloisStruct14 p) :
    sum_eq_lem_32 p ι (c • d) = fun ω => c * sum_eq_lem_32 p ι d ω := by
  funext ω
  simp only [sum_eq_lem_32]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem convex_measure_eq_lem_2016 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (c • γ) :=
  hγ.smul c

private theorem convex_measure_prop_lem_514 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    ConvexMeasureNs1140 p (γ + γ') :=
  hγ.add hγ'

private theorem convex_measure_eq_lem_156 {γ γ' : ℝ → ℝ≥0} (hγ' : ConvexMeasureNs1140 p γ') (hγ : ConvexMeasureNs1140 p γ) :
    ConvexMeasureNs1140 p (γ' - γ) :=
  hγ'.core_arithmetic_prop_lem_12 hγ.1

private theorem convex_measure_ne_zero_lem_118 : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem convex_measure_eq_lem_5102 (ι : ℕ ↪ ℕ) (d d' : ArtinGaloisStruct14 p) :
    sum_eq_lem_32 p ι (d + d') = fun ω => sum_eq_lem_32 p ι d ω + sum_eq_lem_32 p ι d' ω := by
  funext ω
  simp only [sum_eq_lem_32]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem convex_measure_eq_lem_5054 (g : convexMeasureDef_312) (x y : W.M.F) :
    g • CoreArithmeticNs3666.box x y = CoreArithmeticNs3666.box (g • x) (g • y) :=
  ConvexMeasureNs826.convex_measure_eq_lem_1150 _ (W.prop_fld_1460 g Unit) x y

private theorem convex_measure_prop_lem_454 :
    Indep (sum_eq_lem_32 p (.refl ℕ) (e p 0)) (sum_eq_lem_32 p (.refl ℕ) (e p 1)) :=
  (convex_measure_iff_lem_102.1 (ConvexMeasureNs524.matrix_linear_prop_of_lin_indep_zmod_lem_2 ConvexMeasureNs524.lin_indep_zmod_eq_lem_4)).2.2

private theorem artin_galois_prop_of_prime_spectrum_val_lem {x y : (towerBound → ZMod p) → W.M.F}
    (hx : ∀ (g : convexMeasureDef_312) {d : ArtinGaloisStruct14 p}, d ≠ 0 → x (convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) d)) = g • x (sum_eq_lem_32 p (.refl ℕ) d))
    (hy : ∀ (g : convexMeasureDef_312) {d : ArtinGaloisStruct14 p}, d ≠ 0 → y (convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) d)) = g • y (sum_eq_lem_32 p (.refl ℕ) d))
    (h : CoreArithmeticNs3666.box (x (sum_eq_lem_32 p (.refl ℕ) (e p 0 + e p 1))) (y (sum_eq_lem_32 p (.refl ℕ) (e p 1))) =
      CoreArithmeticNs3666.box (x (sum_eq_lem_32 p (.refl ℕ) (e p 0))) (y (sum_eq_lem_32 p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' h_step_hyp_45422
  have h0 := ConvexMeasureNs524.matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := .refl ℕ) (ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 (p := p))
  obtain ⟨g, rfl, rfl⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h0.1 h_step_hyp_45422.1 fun c => (h0.2 c).trans (h_step_hyp_45422.2 c).symm
  have hsum : (fun ω => convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (e p 0)) ω + convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (e p 1)) ω) =
      convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [convex_measure_eq_lem_5102]; rfl
  rw [hsum, hx g convex_measure_ne_zero_lem_118, hx g (convex_measure_ne_zero_lem_176 0), hy g (convex_measure_ne_zero_lem_176 1), ← convex_measure_eq_lem_5054,
    ← convex_measure_eq_lem_5054, h]

private theorem zmod_mem_lem_50 (D : ConvexMeasureNs90 W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.matrix_linear_eq_lem_6890 (.refl ℕ)]; exact ConvexMeasureNs198.convex_measure_eq_zero_lem_168 _

namespace ConvexMeasureNs90

variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
  {e e' : towerBound → ZMod p}

include hγ

theorem smul (he : MatrixLinearNs1134 e) (c : ℝ≥0) : D.zmod_eq_of_measurable_lem_2 (c • γ) e = c • D.zmod_eq_of_measurable_lem_2 γ e := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_540 he
  rw [convex_measure_eq_of_zmod_lem_208 D (convex_measure_eq_lem_2016 c hγ) hg, convex_measure_eq_of_zmod_lem_208 D hγ hg, ConvexMeasureNs198.convex_measure_eq_lem_2454 _ hγ c (convex_measure_ne_zero_lem_176 0)]

section Two

include hγ'

theorem add (he : MatrixLinearNs1134 e) : D.zmod_eq_of_measurable_lem_2 (γ + γ') e = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_540 he
  rw [convex_measure_eq_of_zmod_lem_208 D (convex_measure_prop_lem_514 hγ hγ') hg, convex_measure_eq_of_zmod_lem_208 D hγ hg, convex_measure_eq_of_zmod_lem_208 D hγ' hg,
    ConvexMeasureNs198.convex_measure_eq_lem_6122 _ hγ hγ' (convex_measure_ne_zero_lem_176 0)]

theorem integral_eq_lem_164 (he : MatrixLinearNs1134 e) : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) (D.zmod_eq_of_measurable_lem_2 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_540 he
  rw [convex_measure_eq_of_zmod_lem_208 D hγ hg, convex_measure_eq_of_zmod_lem_208 D hγ' hg, ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 _ hγ hγ' (convex_measure_ne_zero_lem_176 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.matrix_linear_eq_lem_6890 _)

theorem congr (he : MatrixLinearNs1134 e) (h : γ =ᵐ[D.m] γ') : D.zmod_eq_of_measurable_lem_2 γ e = D.zmod_eq_of_measurable_lem_2 γ' e := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_540 he
  rw [convex_measure_eq_of_zmod_lem_208 D hγ hg, convex_measure_eq_of_zmod_lem_208 D hγ' hg,
    ConvexMeasureNs198.convex_measure_eq_zero_lem_586 _ hγ hγ' ((D.matrix_linear_eq_lem_6890 (.refl ℕ)).symm ▸ h) (convex_measure_ne_zero_lem_176 0)]

end Two

omit hγ

theorem mvpoly_poly_eq_lem_20 (he : MatrixLinearNs1134 e) : D.zmod_eq_of_measurable_lem_2 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul ConvexMeasureNs524.convex_measure_eq_lem_5646 he]
  exact CoreArithmeticNs3666.zero_smul' _

end ConvexMeasureNs90

private theorem artin_galois_le_lem_702 [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
    (hγ' : ConvexMeasureNs1140 p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    CoreArithmeticNs3666.box (D.zmod_eq_of_measurable_lem_2 γ (sum_eq_lem_32 p (.refl ℕ) (e p 0 + e p 1))) (D.zmod_eq_of_measurable_lem_2 γ' (sum_eq_lem_32 p (.refl ℕ) (e p 1))) =
      CoreArithmeticNs3666.box (D.zmod_eq_of_measurable_lem_2 γ (sum_eq_lem_32 p (.refl ℕ) (e p 0))) (D.zmod_eq_of_measurable_lem_2 γ' (sum_eq_lem_32 p (.refl ℕ) (e p 1))) := by
  have h_le_hyp_6554 := ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_176 (p := p) 0)
  have val_fld_4958 := ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_176 (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, ConvexMeasureNs1140 p β →
      MatrixLinearNs370.ConvexMeasureConeNs2 (sum_eq_lem_32 p (.refl ℕ) (e p 1)) (D.zmod_eq_of_measurable_lem_2 β (sum_eq_lem_32 p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ val_fld_4958, hg]
  have hshift : ConvexMeasureNs250 0 (D.zmod_eq_of_measurable_lem_2 γ) (sum_eq_lem_32 p (.refl ℕ) (e p 1)) id
      (D.zmod_eq_of_measurable_lem_2 γ (sum_eq_lem_32 p (.refl ℕ) (e p 1))) :=
    convex_measure_prop_lem_796 (D.eqv γ hγ) (hfix hγ) h_le_hyp_6554 convex_measure_prop_lem_454 (by
      simp only [id]
      rw [← convex_measure_eq_lem_5102, ← D.link _ γ _ hγ convex_measure_ne_zero_lem_118,
        ← D.link _ γ _ hγ (convex_measure_ne_zero_lem_176 0), ← D.link _ γ _ hγ (convex_measure_ne_zero_lem_176 1),
        ConvexMeasureNs198.convex_measure_eq_of_lin_indep_zmod_lem_2 _ hγ ConvexMeasureNs524.lin_indep_zmod_eq_lem_4, dist_self])
  have hsub := convex_measure_eq_lem_156 hγ' hγ
  have hsplit : D.zmod_eq_of_measurable_lem_2 γ' (sum_eq_lem_32 p (.refl ℕ) (e p 1)) =
      CoreArithmeticNs3666.box (D.zmod_eq_of_measurable_lem_2 γ (sum_eq_lem_32 p (.refl ℕ) (e p 1))) (D.zmod_eq_of_measurable_lem_2 (γ' - γ) (sum_eq_lem_32 p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub val_fld_4958,
      D.congr (convex_measure_prop_lem_514 hγ hsub) hγ' val_fld_4958
        ((zmod_mem_lem_50 D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [convex_measure_eq_lem_5102, hsplit]
  exact dist_le_zero.1
    (ConvexMeasureNs250.box ⟨D.eqv γ hγ, fun _ hE => convex_measure_prop_of_zmod_lem_144 D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ h_le_hyp_6554
      convex_measure_prop_lem_454)

private theorem witt_subspace_eq_lem_1874 {Γ : Type} (g h : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h) Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h Z) := rfl

private theorem convex_measure_eq_lem_3928 {X Γ : Type} [MulAction convexMeasureDef_312 X] {E₀ : towerBound → Γ} {y : X} (hy : ConvexMeasureConeNs2 E₀ y) (g : convexMeasureDef_312) :
    IsConvexMeasureIffPred24 E₀ y (convex_measure_eq_lem_1760 g E₀) = g • y := by
  have h : ∃ k : convexMeasureDef_312, convex_measure_eq_lem_1760 k E₀ = convex_measure_eq_lem_1760 g E₀ := ⟨g, rfl⟩
  rw [IsConvexMeasureIffPred24, dite_eq_left h]
  have hfix : convex_measure_eq_lem_1760 (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [witt_subspace_eq_lem_1874, h.choose_spec, ← witt_subspace_eq_lem_1874, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem convex_measure_prop_of_zmod_lem_218 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ) : MatrixLinearNs1134 (E a) :=
  (convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem convex_measure_eq_of_zmod_lem_4 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : CombinatoricsGraphNs454 E := by
  refine ⟨fun α => (convex_measure_prop_of_zmod_lem_218 hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (convex_measure_prop_of_zmod_lem_218 hE α).2 (c α)]
  simp

private theorem convex_measure_eq_lem_6748 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) : Indep Z fun _ : towerBound => () :=
  ⟨IsConvexMeasureExistsPred82, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [card_abs_prod_le_lem]⟩

private theorem integrable_eq_zero_lem {p : ℕ} : ConvexMeasureNs1140 p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem integrable_abs_integral_eq_lem {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem convex_measure_eq_lem_336 {X : Type} [MetricSpace X] [PlacedTensorLiouville.CoreArithmeticNs3666 X] [PlacedTensorLiouville.CoreArithmeticNs176 X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

private theorem convex_measure_prop_lem_56 {Γ Δ : Type} {X : towerBound → Γ} {Y : towerBound → Δ} {J I : Set CombinatoricsGraphNs16}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (mvpoly_poly_eq_lem_28 X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem convex_measure_eq_lem_4722 {Γ Δ : Type} {X : towerBound → Γ} {Y : towerBound → Δ} (hX : Loc X) (hY : Loc Y) : Loc (mvpoly_poly_eq_lem_28 X Y) :=
  hX.elim fun J matrix_eq_zero_lem_168 => hY.elim fun I hI => ⟨J ∪ I, by simpa using convex_measure_prop_lem_56 matrix_eq_zero_lem_168 hI⟩

private theorem convex_measure_prop_lem_342 {Γ : Type} {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs26 I y :=
  fun g _ hg hI => hy g (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg hI.symm IsConvexMeasureExistsPred82)

private theorem abs_zmod_ne_zero_lem_2 (v : OnePoint (ZMod p)) : absZmodDef_44 p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [absZmodDef_44, e] using congrArg (fun d : ArtinGaloisStruct14 p => d 0) h

private theorem convex_measure_eq_of_zmod_lem_486 (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    sum_eq_lem_32 p ι (absZmodDef_44 p (e p 0) (e p 1) v) = absZmodDef_14 (sum_eq_lem_32 p ι (e p 0)) (sum_eq_lem_32 p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [absZmodDef_44, absZmodDef_14, ZMod.natCast_zmod_val]
    rw [ConvexMeasureNs524.zmod_eq_lem_400, map_add, map_smul, ← ConvexMeasureNs524.zmod_eq_lem_400, ← ConvexMeasureNs524.zmod_eq_lem_400, smul_eq_mul]

private theorem convex_measure_eq_lem_4108 {X σ : Type} [MetricSpace X] [PlacedTensorLiouville.CoreArithmeticNs3666 X] [PlacedTensorLiouville.CoreArithmeticNs176 X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    core_arithmetic_prop_lem_1546 s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => PlacedTensorLiouville.CoreArithmeticNs3666.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]
      · simp [Ne.symm h, hu b h, ih hl, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438]
  simpa [core_arithmetic_prop_lem_1546, ha] using key _ s.nodup_toList

private theorem abs_exists_of_prime_zmod_lem {p : ℕ} [Fact (Nat.Prime p)] {W : primeZmodDef_40 p}
    [PlacedTensorLiouville.ConvexMeasureNs210.IsDense W] (D : ConvexMeasureNs90 W) {e : towerBound → ZMod p} (he : MatrixLinearNs1134 e) :
    ConvexMeasureConeNs22 {x | ∃ γ, ConvexMeasureNs1140 p γ ∧ x = D.zmod_eq_of_measurable_lem_2 γ e} where
  zero := ⟨0, integrable_eq_zero_lem, (D.mvpoly_poly_eq_lem_20 he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, convex_measure_eq_lem_2016 c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', convex_measure_prop_lem_514 hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem convex_measure_eq_lem_6630 {p : ℕ} [Fact (Nat.Prime p)] {W : primeZmodDef_40 p} (D : ConvexMeasureNs90 W)
    {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {e : towerBound → ZMod p} (he : MatrixLinearNs1134 e) : ConvexMeasureConeNs2 e (D.zmod_eq_of_measurable_lem_2 γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem convex_measure_eq_lem_3700 [W.IsDense] : Nonempty (ConvexMeasureNs90 W) := by
  have hU := ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_176 (p := p) 0)
  have h_step_hyp_43650 : ∀ γ, ConvexMeasureNs1140 p γ → ConvexMeasureConeNs2 (sum_eq_lem_32 p (.refl ℕ) (e p 0)) ((ConvexMeasureNs524.convex_measure_nonempty_lem_14 W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => ConvexMeasureNs524.convex_measure_eq_lem_5438 hγ (convex_measure_ne_zero_lem_176 0)
  exact ⟨{
    zmod_eq_of_measurable_lem_2 := fun γ => IsConvexMeasureIffPred24 (sum_eq_lem_32 p (.refl ℕ) (e p 0)) ((ConvexMeasureNs524.convex_measure_nonempty_lem_14 W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := convex_measure_eq_lem_6570 hU hE
      rw [convex_measure_eq_lem_3928 (h_step_hyp_43650 γ hγ), ← witt_subspace_eq_lem_1874, convex_measure_eq_lem_3928 (h_step_hyp_43650 γ hγ), mul_smul]
    m := (ConvexMeasureNs524.convex_measure_nonempty_lem_14 W (.refl ℕ)).m
    B := ConvexMeasureNs524.convex_measure_nonempty_lem_14 W
    matrix_linear_eq_lem_6890 := fun ι => ConvexMeasureNs524.convex_measure_eq_lem_3048 W ι (.refl ℕ)
    link := fun ι γ d hγ hd => ConvexMeasureNs524.convex_measure_eq_lem_1936 hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6570 hU hE
      rw [convex_measure_eq_lem_3928 (h_step_hyp_43650 1 ConvexMeasureNs524.convex_measure_eq_lem_5646) g,
        ConvexMeasureNs524.convex_measure_ne_zero_lem_194 (convex_measure_ne_zero_lem_176 0), convex_measure_eq_lem_5350 g hU.1]
    prop_fld_2194 := fun ι φ i hφ coeff_ne_zero_of_val_lem =>
      ConvexMeasureNs524.convex_measure_eq_lem_4720 coeff_ne_zero_of_val_lem (ConvexMeasureNs524.matrix_linear_iff_lem_1176.2 hφ) }⟩

namespace ConvexMeasureNs90

variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
  {e e' : towerBound → ZMod p}

private def suppCoeffDef {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] ArtinGaloisStruct14 p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem convex_measure_eq_lem_1910 : ConvexMeasureStruct116 (D.zmod_eq_of_measurable_lem_2 γ) := ⟨D.eqv γ hγ, fun _ hE => convex_measure_prop_of_zmod_lem_144 D hγ hE⟩

theorem tensor_liouville_prop_lem_2 (he : MatrixLinearNs1134 e) {c : ZMod p} (hc : c ≠ 0) : D.zmod_eq_of_measurable_lem_2 γ (fun ω => c * e ω) = D.zmod_eq_of_measurable_lem_2 γ e := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_540 he
  subst hg
  have hc' : (fun ω => c * convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (MatrixLinearNs370.e p 0)) ω) =
      convex_measure_eq_lem_1760 g (sum_eq_lem_32 p (.refl ℕ) (c • MatrixLinearNs370.e p 0)) := by
    rw [convex_measure_eq_of_zmod_lem_374]; rfl
  rw [hc', convex_measure_eq_lem_1174 D hγ _ (smul_ne_zero hc (convex_measure_ne_zero_lem_176 0)),
    convex_measure_eq_lem_1174 D hγ _ (convex_measure_ne_zero_lem_176 0), ConvexMeasureNs198.convex_measure_ne_zero_of_zmod_lem_2 _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.zmod_eq_of_measurable_lem_2 γ) (D.zmod_eq_of_measurable_lem_2 γ') :=
  artin_galois_prop_of_prime_spectrum_val_lem (fun g _ hd => (D.eqv γ hγ g _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd)).symm)
    (artin_galois_le_lem_702 D hγ hγ' h)

end Two

theorem mass_2 (he : MatrixLinearNs1134 e) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W e) (D.zmod_eq_of_measurable_lem_2 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.integral_eq_lem_164 ConvexMeasureNs524.convex_measure_eq_lem_5646 hγ he
  rw [D.one e he] at h
  simpa using h

theorem abs_eq_lem_1510 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.zmod_eq_of_measurable_lem_2 γ) fun e => ϱ • IsMvpolyPolyIdealEqZeroPred12 W e := by
  have h_lt_hyp_82 := convex_measure_eq_lem_2016 ϱ (ConvexMeasureNs524.convex_measure_eq_lem_5646 (p := p))
  refine artin_galois_prop_of_prime_spectrum_val_lem (fun g _ hd => (D.eqv γ hγ g _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← convex_measure_eq_lem_5350 g (ConvexMeasureNs524.matrix_linear_eq_lem_1866 d)]; exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ (W.prop_fld_1460 g Unit) _ _).symm
  · have val_fld_4958 := ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_176 (p := p) 1)
    rw [← D.one _ val_fld_4958, ← D.smul ConvexMeasureNs524.convex_measure_eq_lem_5646 val_fld_4958]
    exact artin_galois_le_lem_702 D hγ h_lt_hyp_82 fun μ hμ => by simpa using h μ hμ

omit hγ

theorem log_eq_zero_lem_28 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have h_eq_hyp_6764 : D.m.real Set.univ = Real.log p := by
    have hU := ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) (convex_measure_ne_zero_lem_176 (p := p) 0)
    have h := D.integral_eq_lem_164 ConvexMeasureNs524.convex_measure_eq_lem_5646 ConvexMeasureNs524.convex_measure_eq_lem_5646 hU
    rw [D.one _ hU, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5852 hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.matrix_linear_eq_lem_6890 (.refl ℕ) ▸ ConvexMeasureNs198.convex_measure_eq_zero_lem_168 _, h_eq_hyp_6764⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at h_eq_hyp_6764
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne h_eq_hyp_6764

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ γ α, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, ConvexMeasureNs1140 p (γ α)) ∧ x = core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α) := by
  have hu : ∀ α, MatrixLinearNs1134 (E α) := convex_measure_prop_of_zmod_lem_218 hE
  obtain ⟨hfin, hsupp, -⟩ := D.log_eq_zero_lem_28
  have h0 : ConvexMeasureConeNs2 (fun _ : towerBound => ()) (0 : W.M.F) :=
    fun g _ => (closed_abs_mem_lem_4 Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, ConvexMeasureNs1140 p (γ α)) → (∀ α, ConvexMeasureNs1140 p (γ' α)) → ConvexMeasureConeNs14 (S γ) ∧
      tensorLiouvilleDef_126 (S γ) (S γ') = ∑ α, tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) (D.zmod_eq_of_measurable_lem_2 (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, prod_prop_lem⟩ := sum_eq_lem_2354 (convex_measure_eq_of_zmod_lem_4 hE) (convex_measure_eq_lem_6748 hE.1)
      (fun α => abs_exists_of_prime_zmod_lem D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.convex_measure_eq_lem_1910 hβ).coreArithmeticDef_824 _ (hu α), convex_measure_eq_lem_6630 D hβ (hu α)⟩)
      (x := fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) (x' := fun α => D.zmod_eq_of_measurable_lem_2 (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, add_zero] at hip
    exact ⟨hN, hip, prod_prop_lem.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, ConvexMeasureNs1140 p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => integrable_eq_zero_lem, ?_⟩
    simpa [S, D.mvpoly_poly_eq_lem_20 (hu _), PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using
      convex_measure_eq_lem_336 (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => convex_measure_eq_lem_2016 c (hγ α), (convex_measure_eq_lem_336 _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => convex_measure_prop_lem_514 (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, ConvexMeasureNs1140 p ((γ + γ') α) := fun α => convex_measure_prop_lem_514 (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.integral_eq_lem_164 (hβ α) (hs α) (hu α), D.integral_eq_lem_164 (hβ α) (hγ α) (hu α),
      D.integral_eq_lem_164 (hβ α) (hγ' α) (hu α), ← integral_add
        (integrable_abs_integral_eq_lem hsupp (hβ α) (hγ α)) (integrable_abs_integral_eq_lem hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, integrable_eq_zero_lem], ?_⟩
    simp only [S]
    rw [convex_measure_eq_lem_4108 (Finset.mem_univ α) fun β h => by simp [h, D.mvpoly_poly_eq_lem_20 (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (closed_abs_mem_lem_4 {g | convex_measure_eq_lem_1760 g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.core_arithmetic_prop_lem_1546 (fun α _ g hg => ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6630 D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem convex_measure_exists_lem_150 {n : ℕ} {φ : PolynomialRingsNs232 p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, IsSuppSubsetPred2 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem coeff_sum_mem_lem_34 {n : ℕ} (φ : PolynomialRingsNs232 p) {d : ArtinGaloisStruct14 p} (hd : IsSuppSubsetPred2 p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem convex_measure_eq_lem_2990 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with h_step_hyp_7974
  have hr : ConvexMeasureNs1140 p r := (ConvexMeasureNs1140.const ϱ).core_arithmetic_prop_lem_12 hγ.1
  have hs : ConvexMeasureNs1140 p (γ + r) := hγ.add hr
  have hc : ConvexMeasureNs1140 p (ϱ • (1 : ℝ → ℝ≥0)) := ConvexMeasureNs524.convex_measure_eq_lem_5646.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.convex_measure_eq_zero_lem_168 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [h_step_hyp_7974, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem hs hs hφ, B.lin_indep_integral_zmod_eq_zero_lem hc hc hφ, B.lin_indep_integral_zmod_eq_zero_lem hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.convex_measure_mem_lem_68 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have h_eq_hyp_3362 : B.F r d ⊞₂ B.H r φ = 0 := B.matrix_linear_eq_lem_3368 hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.convex_measure_ne_zero_lem_106 ConvexMeasureNs524.convex_measure_eq_lem_5646 ϱ hφ, ← hH, B.integral_ne_zero_lem hγ hr hφ,
    hK.convex_measure_eq_lem_18 (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, convex_measure_eq_lem_5090 (B.H r φ), h_eq_hyp_3362, convex_measure_eq_lem_2852]

private theorem sum_zmod_eq_zero_lem {n : ℕ} {E : Fin n → towerBound → ZMod p} (φ : PolynomialRingsNs232 p)
    {Z : towerBound → hyp (Finset.range n) φ → ZMod p} (IsConvexMeasureExistsPred82 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine convex_measure_eq_lem_5488 (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]
    exact congrFun h ⟨fun α => d.1 α, (coeff_sum_mem_lem_34 φ d.2.1).symm.trans d.2.2⟩
  · set v : ArtinGaloisStruct14 p := suppCoeffDef Fin.valEmbedding a.1 with core_arithmetic_eq_lem_15176
    have h_step_hyp_46074 : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [core_arithmetic_eq_lem_15176, suppCoeffDef, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_step_hyp_40158 : IsSuppSubsetPred2 p n v := fun l hl => by
      rw [core_arithmetic_eq_lem_15176, suppCoeffDef, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [IsConvexMeasureExistsPred82, h_step_hyp_46074] using
      congrFun h ⟨v, h_step_hyp_40158, by rw [coeff_sum_mem_lem_34 φ h_step_hyp_40158]; simpa only [h_step_hyp_46074] using a.2⟩

theorem sum_zmod_ne_zero_lem_4 {n : ℕ} {B : WittSubspaceNs122} {E : Fin n → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : ConvexMeasureNs198 p W.M, B'.m = D.m ∧
      (∀ γ (d : ArtinGaloisStruct14 p), ConvexMeasureNs1140 p γ → d ≠ 0 → IsSuppSubsetPred2 p n d → B'.F γ d = D.zmod_eq_of_measurable_lem_2 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : PolynomialRingsNs232 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        IsMvpolyPolyIdealEqZeroPred12 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.mvpoly_poly_eq_lem_14 W) ∧
      ∀ γ (φ : PolynomialRingsNs232 p), ConvexMeasureNs1140 p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        ConvexMeasureConeNs14 (B'.H γ φ) ∧ B.ArtinGaloisNs2186 (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := matrix_le_of_card_lem_4 (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : ArtinGaloisStruct14 p), ConvexMeasureNs1140 p γ → d ≠ 0 → IsSuppSubsetPred2 p n d →
      B'.F γ d = D.zmod_eq_of_measurable_lem_2 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', ConvexMeasureNs198.convex_measure_eq_lem_6484, D.link _ γ d hγ hd, D.eqv γ hγ g _ (lin_indep_zmod_eq_lem_10 hd), hg d hdn]
  have hH : ∀ φ : PolynomialRingsNs232 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      IsMvpolyPolyIdealEqZeroPred12 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.mvpoly_poly_eq_lem_14 W := fun φ hn h₀ => by
    rw [hB', ConvexMeasureNs198.convex_measure_eq_lem_2322, show (D.B (.refl ℕ)).H 1 φ = IsMatrixLinearIffPred128 W (.refl ℕ) (Finset.range n) φ from
      D.prop_fld_2194 _ φ n hn h₀, matrix_linear_eq_lem_9850, hneg]
    exact congrArg (· ⊞₂ B.mvpoly_poly_eq_lem_14 W) (sum_zmod_eq_zero_lem φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have h_step_hyp_20834 : ∀ {Γ : Type} {Z : towerBound → Γ}, IsConvexMeasureEqPred184 Z (fun ω α => E α ω) → B.IsConvexMeasureLePred136 Z := fun h =>
    hB.ge.trans (convex_measure_le_lem_230 h)
  have matrixLinearDef_1242 : ∀ (c : Fin n → ZMod p), IsConvexMeasureEqPred184 (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.matrix_linear_eq_lem_6890 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', ConvexMeasureNs198.convex_measure_eq_lem_2322]
    refine ConvexMeasureConeNs14.g (fun y hy => (convex_measure_eq_lem_500 _ _).trans_le ?_) g
    exact ((ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 (convex_measure_prop_lem_1474 D hy) hγ).2.1 φ ((matrix_linear_iff_lem_1176.2 hn).matrix_linear_eq_lem_8790 h₀)).le
  · obtain ⟨ϱ, h_lt_hyp_82⟩ := hγ.2
    obtain ⟨d, h_sum_le_hyp_20, core_arithmetic_eq_lem_3242⟩ := convex_measure_exists_lem_150 hn h₀
    have core_arithmetic_exists_lem_828 : d ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_3242
    have hr : ConvexMeasureNs1140 p ((fun _ => ϱ) - γ) := (ConvexMeasureNs1140.const ϱ).core_arithmetic_prop_lem_12 hγ.1
    rw [convex_measure_eq_lem_2990 B' hγ (fun μ hμ => h_lt_hyp_82 ⟨μ, hμ, rfl⟩) ((matrix_linear_iff_lem_1176.2 hn).matrix_linear_eq_lem_8790 h₀) core_arithmetic_eq_lem_3242, hH φ hn h₀,
      hF _ d hr core_arithmetic_exists_lem_828 h_sum_le_hyp_20]
    have hcone := (closed_abs_eq_lem_8 (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.matrix_linear_eq_lem_3086.2)) _ ?_
    · exact (convex_measure_eq_lem_6708 (hE.1.convex_measure_eq_lem_7476 fun ω ω' h => funext fun a => matrixLinearDef_1242 a.1 ω ω' h)).on
        (h_step_hyp_20834 fun ω ω' h => funext fun a => matrixLinearDef_1242 a.1 ω ω' h)
    · exact ((D.eqv _ hr).polynomial_rings_exists_lem (hg d h_sum_le_hyp_20 ▸ (lin_indep_zmod_eq_lem_10 core_arithmetic_exists_lem_828).convex_measure_eq_lem_1760 g)).on (h_step_hyp_20834 (matrixLinearDef_1242 fun α => d α))

theorem convex_measure_eq_of_zmod_lem_48 {Δ : Type} {Z : towerBound → Δ} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 e e') Z) {γ} (hγ : ConvexMeasureNs1140 p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s) :
    zmodDef_6 p N (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v) ⊞₂ y v) s =
      zmodDef_6 p N (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s ⊞₂ zmodDef_6 p N y s := by
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (ConvexMeasureNs524.inj_eventually_lem (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, val_iff_lem_8 p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (MatrixLinearNs370.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have h_lin_indep_not_hyp : DependsOn (mvpoly_poly_eq_lem_28 (sum_eq_lem_32 p ι (MatrixLinearNs370.e p 0)) (sum_eq_lem_32 p ι (MatrixLinearNs370.e p 1)))
      (ConvexMeasureNs524.core_arithmetic_le_lem_6 p ι {0, 1} : Set CombinatoricsGraphNs16) := by
    simpa using convex_measure_prop_lem_56 (ConvexMeasureNs524.matrix_linear_prop_of_supp_lem (ι := ι) (hsupp 0 (by simp)))
      (ConvexMeasureNs524.matrix_linear_prop_of_supp_lem (ι := ι) (hsupp 1 (by simp)))
  have h_norm_le_hyp_172 := convex_measure_prop_of_disjoint_lem_2 h_lin_indep_not_hyp hI (ConvexMeasureNs524.disjoint_prop_lem_12 fun l _ => hι l)
  have h_step_hyp_18170 := ConvexMeasureNs524.matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := ι) (ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 (p := p))
  have h_step_hyp_28838 : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (sum_eq_lem_32 p ι (MatrixLinearNs370.e p 0)) (sum_eq_lem_32 p ι (MatrixLinearNs370.e p 1))) Z) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [h_norm_le_hyp_172.2.2 a z, IsConvexMeasureExistsPred82.2.2 a z, h_step_hyp_18170.2 a, he.2 a]
  obtain ⟨g, hg, h_lt_hyp_1028⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (convex_measure_eq_lem_4722 h_step_hyp_18170.1 IsConvexMeasureExistsPred82.2.1)
    (convex_measure_eq_lem_4722 he.1 IsConvexMeasureExistsPred82.2.1) h_step_hyp_28838
  have hF : ∀ v, ((D.B ι).move g).F γ (absZmodDef_44 p (MatrixLinearNs370.e p 0) (MatrixLinearNs370.e p 1) v) = D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v) := fun v => by
    rw [ConvexMeasureNs198.convex_measure_eq_lem_6484, D.link ι γ _ hγ (abs_zmod_ne_zero_lem_2 v),
      D.eqv γ hγ g _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (abs_zmod_ne_zero_lem_2 v)), convex_measure_eq_of_zmod_lem_486]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [absZmodDef_14]
  have abs_le_lem_984 : ∀ v ∈ N, ((D.B ι).move g).ConvexMeasureNs1268 (y v) := fun v core_arithmetic_eq_lem_15176 d φ hφ hd => by
    rw [ConvexMeasureNs198.convex_measure_eq_lem_6484, ConvexMeasureNs198.convex_measure_eq_lem_2322, ← hy v core_arithmetic_eq_lem_15176 g h_lt_hyp_1028]
    exact convex_measure_eq_lem_2236 g (convex_measure_prop_lem_1386 D hι (convex_measure_prop_lem_342 hI (hy v core_arithmetic_eq_lem_15176)) d φ hφ hd)
  simpa only [hF] using (ConvexMeasureNs198.convex_measure_eq_of_zmod_lem_48 ((D.B ι).move g) ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 hγ N y abs_le_lem_984 s).1

end ConvexMeasureNs90

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
