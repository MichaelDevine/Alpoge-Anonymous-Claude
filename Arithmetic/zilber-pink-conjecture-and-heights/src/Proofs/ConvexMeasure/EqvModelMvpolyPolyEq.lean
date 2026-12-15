module

public import Proofs.ConvexMeasure.MatrixLinearNs370MeasurableEq40Part2
public import Proofs.ConvexMeasure.FlatIntegrableEq88
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableExpAbsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Eqv
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Eqv (polynomial_rings_exists_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Eqv
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (core_arithmetic_eq_lem_17486 convex_measure_eq_lem_930)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (convex_measure_eq_lem_7594 IsTensorLiouvilleLtPred)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14 (integrable_integral_eq_of_tendsto_lem smul)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (core_arithmetic_ne_zero_lem_424 mono)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs352 convex_measure_eq_zero_lem_192 convex_measure_prop_of_surj_lem_8 abs_eq_lem_178 propIndicator convex_measure_le_lem_1746)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_5010 convex_measure_eq_lem_5534 convex_measure_iff_lem_316)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046 (integrable_abs_integral_eq_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (H convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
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

section MatrixLinearNs1134

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → towerBound → Γ}

theorem MatrixLinearNs1134.mvpoly_poly_eq_lem (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) : MatrixLinearNs1134 (E α) := (convex_measure_iff_lem_316.mp hE).1 α

theorem MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : MatrixLinearNs1134 fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact MatrixLinearNs1134.comp hE (convex_measure_prop_of_surj_lem_8 f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem MatrixLinearNs1134.convex_measure_eq_lem_4506 (hE : MatrixLinearNs1134 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (convex_measure_iff_lem_102.mp (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.funSplitAt a Γ) :
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem zmod_eq_of_prime_lem_20 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → towerBound → ZMod p, MatrixLinearNs1134 fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem MatrixLinearNs1134.convex_measure_eq_lem_6604 {E' : σ → towerBound → Γ} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' α ω) : ∃ g : convexMeasureDef_312, ∀ α, MatrixLinearNs370.convex_measure_eq_lem_1760 g (E α) = E' α :=
  (conj' hE.1 h_exp_le_hyp_114.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hE h_exp_le_hyp_114)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end MatrixLinearNs1134

theorem sum_mem_of_measurable_lem_6 {L : Type} [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : FilteredRingGrading.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → FilteredRingGrading L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (core_arithmetic_prop_lem_1546 s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => CoreArithmeticNs3666.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using FilteredRingGrading.Flat.mvpoly_poly_eq_lem_20 Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [core_arithmetic_prop_lem_1546, Finset.sum_toList] using key s.toList

section h_step_hyp_36370

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ S : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)

theorem convex_measure_eq_lem_2378 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (core_arithmetic_prop_lem_1546 s x) = core_arithmetic_prop_lem_1546 s fun α => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x α) := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, ConvexMeasureNs826.convex_measure_eq_lem_1150, ih]

theorem convex_measure_eq_lem_1608 (x : M.F) : (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 := ConvexMeasureNs826.convex_measure_eq_lem_1608 φ hφ x

theorem integral_eq_lem_136 (x y : M.F) (a : ℝ) :
    FilteredRingGrading.IsIntegralLePred10 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) a = FilteredRingGrading.IsIntegralLePred10 x y a := by
  unfold FilteredRingGrading.IsIntegralLePred10 ConvexMeasureNs826.matrix_linear_prop_lem_2170
  rw [FilteredRingGrading.convex_measure_eq_lem_3946 _ _ _ φ.matrix_linear_eq_lem_1646]

theorem convex_measure_eq_lem_4450 {J : Type} {x x' : J → M.F} (h : FilteredRingGrading.ConvexMeasureNs1104 x x') :
    FilteredRingGrading.ConvexMeasureNs1104 (fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x j)) fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x' j) :=
  ⟨fun j => ConvexMeasureNs826.convex_measure_eq_lem_2072 φ hφ (h.matrix_linear_eq_lem_3368 j), fun i j =>
    ⟨ConvexMeasureNs826.convex_measure_prop_lem_716 φ hφ (h.matrix_linear_eq_lem_3368 i) (h.polynomial_rings_prop_lem_2038 i j).1,
      ConvexMeasureNs826.convex_measure_prop_lem_716 φ hφ (h.matrix_linear_eq_lem_3368 i) (h.polynomial_rings_prop_lem_2038 i j).2⟩⟩

end h_step_hyp_36370

section Model

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

theorem convex_measure_eq_lem_4780 (g : convexMeasureDef_312) (x y : W.M.F) (a : ℝ) :
    FilteredRingGrading.IsIntegralLePred10 (g • x) (g • y) a = FilteredRingGrading.IsIntegralLePred10 x y a :=
  integral_eq_lem_136 (W.act.hom g) (W.prop_fld_1460 g Unit) x y a

theorem ConvexMeasureConeNs2.convex_measure_prop_lem_930 {Z : towerBound → Γ} {y z : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (hz : ConvexMeasureConeNs2 Z z) (a b : ℝ) :
    ConvexMeasureConeNs2 Z (FilteredRingGrading.propIndicator (y.step a ⊓ z.step b) : W.M.F) ∧
      ConvexMeasureConeNs2 Z (FilteredRingGrading.propIndicator (y.step a ⊔ z.step b) : W.M.F) := by
  have core_arithmetic_exists_lem_630 : ∀ {x : W.M.F}, ConvexMeasureConeNs2 Z x → ∀ g : ↥convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hx g hg]
  constructor <;> intro g hg <;>
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
    unfold ConvexMeasureNs210.matrix_linear_eq_lem_120 ConvexMeasureNs826.matrix_linear_prop_lem_2170
    rw [FilteredRingGrading.convex_measure_eq_lem_568]
    simp only [OrderHom.coe_mk, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, core_arithmetic_exists_lem_630 hy g hg, core_arithmetic_exists_lem_630 hz g hg]

theorem convex_measure_eq_lem_3658 [W.IsDense] {E : towerBound → Γ} {Z : towerBound → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : ConvexMeasureConeNs2 Z y) (a b : ℝ) :
    val ((IsMvpolyPolyIdealEqZeroPred12 W E).step a ⊓ y.step b) = val ((IsMvpolyPolyIdealEqZeroPred12 W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.core_arithmetic_ne_zero_lem_424 h
  have h_step_hyp_6098 : ConvexMeasureNs352 W B.I (B.g⁻¹ • y) := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy hoff
  have hY : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ E)) B.I := by
    unfold ConvexMeasureNs106.ArtinGaloisNs2186
    rw [← ConvexMeasureNs106.convex_measure_iff_lem_210 (B.g : Equiv.Perm towerBound), ← convex_measure_eq_lem_5010, CombinatoricsGraphNs104.convex_measure_eq_lem_930]
    exact hon
  have hF : B.g⁻¹ • IsMvpolyPolyIdealEqZeroPred12 W E = IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 B.g⁻¹ E) := convex_measure_eq_lem_5350 B.g⁻¹ h.1
  have core_arithmetic_exists_lem_630 : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 B.g⁻¹ E)).step a ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F B.I :=
    ⟨ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ E)), a, ⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_6660 hY⟩, ConvexMeasureNs406.convex_measure_eq_lem_6660 hY, rfl⟩
  have key := propIndicator hU (ι := Unit) (h_step_hyp_6098 b)
  rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at key
  calc val ((IsMvpolyPolyIdealEqZeroPred12 W E).step a ⊓ y.step b)
      = ConvexMeasureNs826.matrixLinearDef_900 ((B.g⁻¹ • y).step b ⊓ (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← core_arithmetic_exists_lem_630, ← core_arithmetic_exists_lem_630, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, W.prop_fld_1460]
        rfl
    _ = val ((IsMvpolyPolyIdealEqZeroPred12 W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← core_arithmetic_exists_lem_630, ← core_arithmetic_exists_lem_630, W.prop_fld_1460, W.prop_fld_1460]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

namespace ConvexMeasureNs90

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod p} {e : towerBound → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem convex_measure_eq_zero_lem_1038 : IsFiniteMeasure D.m := (ConvexMeasureNs90.log_eq_zero_lem_28 D).1

theorem convex_measure_eq_zero_lem_168 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (ConvexMeasureNs90.log_eq_zero_lem_28 D).2.1

theorem convex_measure_eq_lem_6648 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (he : MatrixLinearNs1134 e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.zmod_eq_of_measurable_lem_2 γ e = D.zmod_eq_of_measurable_lem_2 γ' e := by
  refine ConvexMeasureNs90.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (ConvexMeasureNs90.log_eq_zero_lem_28 D).2.1

theorem convex_measure_eq_lem_7508 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √q) e = D.zmod_eq_of_measurable_lem_2 γ e := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.convex_measure_eq_lem_6648 (ConvexMeasureNs1140.IsAbsExistsPred256 hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, convex_measure_eq_lem_4808 n hμ]

theorem integral_eq_lem_174 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (he : MatrixLinearNs1134 e) :
    dist (D.zmod_eq_of_measurable_lem_2 γ e) (D.zmod_eq_of_measurable_lem_2 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := ConvexMeasureNs90.log_eq_zero_lem_28 D
  have : IsFiniteMeasure D.m := hm.1
  have core_arithmetic_le_lem_4728 := ConvexMeasureNs2046.integrable_abs_integral_eq_lem hm.2.1 hγ hγ
  have core_arithmetic_le_lem_2850 := ConvexMeasureNs2046.integrable_abs_integral_eq_lem hm.2.1 hγ' hγ'
  have core_arithmetic_le_lem_3670 := ConvexMeasureNs2046.integrable_abs_integral_eq_lem hm.2.1 hγ hγ'
  rw [CoreArithmeticNs3666.abs_le_lem_16, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ConvexMeasureNs90.integral_eq_lem_164 D hγ hγ he,
    ConvexMeasureNs90.integral_eq_lem_164 D hγ' hγ' he, ConvexMeasureNs90.integral_eq_lem_164 D hγ hγ' he, ← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850
  · exact core_arithmetic_le_lem_3670.const_mul 2

def zmodDef_96 (γ : σ → ℝ → ℝ≥0) (E : σ → towerBound → ZMod p) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)

omit [W.IsDense] in
theorem convex_measure_eq_lem_6630 (hγ : ConvexMeasureNs1140 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) :
    ConvexMeasureConeNs2 (fun ω α => E α ω) (D.zmod_eq_of_measurable_lem_2 γ (E α)) :=
  ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem (D.eqv γ hγ) (MatrixLinearNs1134.mvpoly_poly_eq_lem hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem convex_measure_eq_lem_2396 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ConvexMeasureConeNs2 (fun ω α => E α ω) (D.zmodDef_96 γ E) := fun g hg => by
  unfold ConvexMeasureNs90.zmodDef_96; rw [abs_eq_lem_178]
  exact congrArg _ (funext fun α => D.convex_measure_eq_lem_6630 (hγ α) hE α g hg)

omit [W.IsDense] in
theorem convex_measure_eq_lem_7564 (g : convexMeasureDef_312) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : g • D.zmodDef_96 γ E = D.zmodDef_96 γ fun α => convex_measure_eq_lem_1760 g (E α) := by
  unfold ConvexMeasureNs90.zmodDef_96; rw [abs_eq_lem_178]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (MatrixLinearNs1134.mvpoly_poly_eq_lem hE α))

theorem convex_measure_eq_zero_lem_1080 (hγ : ConvexMeasureNs1140 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : ConvexMeasureConeNs2 (fun ω t => E (i t) ω) y) :
    tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ (E a)) y = 0 :=
  convex_measure_eq_zero_lem_192 (MatrixLinearNs1134.convex_measure_eq_lem_4506 hE hi) ((ConvexMeasureNs90.convex_measure_eq_lem_1910 D hγ).coreArithmeticDef_824 _ (MatrixLinearNs1134.mvpoly_poly_eq_lem hE a))
    (Eqv.polynomial_rings_exists_lem (D.eqv γ hγ) (MatrixLinearNs1134.mvpoly_poly_eq_lem hE a)) hy

theorem convex_measure_exists_lem_52 (hE : MatrixLinearNs1134 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, ConvexMeasureNs1140 p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.zmod_eq_of_measurable_lem_2 (γ j) (E (a j))) := by
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    ConvexMeasureNs90.power_2 D (fun _ => 1) (fun _ => Nat.one_pos) hE h_exp_le_hyp_114
  have hc' : FilteredRingGrading.ConvexMeasureNs1104 (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.matrix_linear_eq_lem_3368 _, fun _ _ => hc.polynomial_rings_prop_lem_2038 _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := FilteredRingGrading.ConvexMeasureNs1104.convex_measure_exists_lem_52 (convex_measure_eq_lem_4450 φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem convex_measure_le_of_zmod_lem_72 {γ : ℝ → ℝ≥0} {e : towerBound → ZMod p} (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e)
    {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) {u : W.M.F} (hu : ConvexMeasureConeNs2 Z u) : 0 ≤ tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) u :=
  convex_measure_le_lem_1746 (ConvexMeasureNs90.convex_measure_eq_lem_1910 D hγ) (ConvexMeasureNs90.le D hγ hγ fun _ _ => le_rfl) he
    (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 hu IsConvexMeasureExistsPred82)

omit [W.IsDense] in
private theorem convex_measure_prop_lem_1122 {Δ : Type} {Z : towerBound → Δ} {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (a : ℝ) :
    ConvexMeasureConeNs2 Z (FilteredRingGrading.propIndicator (y.step a) : W.M.F) := by
  simpa using (ConvexMeasureConeNs2.convex_measure_prop_lem_930 hy hy a a).1

private theorem convex_measure_eq_zero_of_zmod_lem_22 {γ : ℝ → ℝ≥0} {e : towerBound → ZMod p} (hγ : ConvexMeasureNs1140 p γ)
    (he : MatrixLinearNs1134 e) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y)
    (h0 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) y = 0) (a : ℝ) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (y.step a) : W.M.F) (D.zmod_eq_of_measurable_lem_2 γ e) = 0 :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1136 (ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem ((ConvexMeasureNs90.convex_measure_eq_lem_1910 D hγ).coreArithmeticDef_824 e he))
    (fun b => by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact convex_measure_le_of_zmod_lem_72 D hγ he IsConvexMeasureExistsPred82 (convex_measure_prop_lem_1122 hy b))
    (by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν}

theorem integral_eq_zero_of_integrable_measurable_lem (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    {y z : W.M.F} (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z y) (abelianHeightsDef_16 : ConvexMeasureConeNs2 Z z) (h_step_hyp_62362 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) y = 0)
    (coreArithmeticDef_1360 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) z = 0) {f g h : Ω → ℝ} (convexMeasureDef_866 : Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ e)) (ry : Φ.Rep g y)
    (separable_eq_lem_16 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := ConvexMeasureConeNs2.convex_measure_prop_lem_930 polynomial_rings_eq_lem_7266 abelianHeightsDef_16
  exact FilteredRingGrading.Flat.integral_eq_zero_of_integrable_measurable_lem convexMeasureDef_866 ry separable_eq_lem_16
    (fun a b => by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact convex_measure_le_of_zmod_lem_72 D hγ he IsConvexMeasureExistsPred82 (hfix a b).1)
    (fun a b => by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact convex_measure_le_of_zmod_lem_72 D hγ he IsConvexMeasureExistsPred82 (hfix a b).2)
    (convex_measure_eq_zero_of_zmod_lem_22 D hγ he IsConvexMeasureExistsPred82 polynomial_rings_eq_lem_7266 h_step_hyp_62362) (convex_measure_eq_zero_of_zmod_lem_22 D hγ he IsConvexMeasureExistsPred82 abelianHeightsDef_16 coreArithmeticDef_1360) hF int

theorem convex_measure_eq_lem_876 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    {y z : W.M.F} (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z y) (abelianHeightsDef_16 : ConvexMeasureConeNs2 Z z) (h_step_hyp_62362 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) y = 0)
    (coreArithmeticDef_1360 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) z = 0) {f g h : Ω → ℝ} (convexMeasureDef_866 : Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ e)) (ry : Φ.Rep g y)
    (separable_eq_lem_16 : Φ.Rep h z) (a : ℝ) :
    FilteredRingGrading.IsIntegralLePred10 (D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ y) z a = FilteredRingGrading.IsIntegralLePred10 (D.zmod_eq_of_measurable_lem_2 γ e) z a + FilteredRingGrading.IsIntegralLePred10 y z a := by
  refine FilteredRingGrading.Flat.convex_measure_eq_lem_876 convexMeasureDef_866 ry separable_eq_lem_16 a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurable_exp_eq_of_cont_lem_2 separable_eq_lem_16 measurableSet_Ici
  have h_eq_hyp_9734 : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, h_eq_hyp_9734]
  exact D.integral_eq_zero_of_integrable_measurable_lem hγ he IsConvexMeasureExistsPred82 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_62362 coreArithmeticDef_1360 convexMeasureDef_866 ry separable_eq_lem_16
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (h_eq_hyp_9734 ▸ ((Φ.memLp convexMeasureDef_866).integrable_mul (Φ.memLp ry)).indicator hA)

theorem integrable_abs_eq_lem_10 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.zmod_eq_of_measurable_lem_2 γ e).schemes_curves_eq_lem_2 := by
  obtain ⟨ρ, hle⟩ := hγ.core_arithmetic_prop_of_computable_lem
  have hγ' : ConvexMeasureNs1140 p (fun μ => ρ - γ μ) := (ConvexMeasureNs1140.const ρ).core_arithmetic_prop_lem_12 hγ.1
  have matrix_linear_le_lem_796 : ConvexMeasureNs1140 p (1 : ℝ → NNReal) := ConvexMeasureNs1140.const 1
  have prod_prop_lem : CoreArithmeticNs3666.box (D.zmod_eq_of_measurable_lem_2 γ e) (D.zmod_eq_of_measurable_lem_2 (fun μ => ρ - γ μ) e) = ρ • IsMvpolyPolyIdealEqZeroPred12 W e := by
    rw [← ConvexMeasureNs90.add D hγ hγ' he,
      D.convex_measure_eq_lem_6648 (hγ.add hγ') (matrix_linear_le_lem_796.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      ConvexMeasureNs90.smul D matrix_linear_le_lem_796 he, D.one e he]
  have hfix : ConvexMeasureConeNs2 e (D.zmod_eq_of_measurable_lem_2 γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have matrix_linear_eq_lem_10524 := FilteredRingGrading.integral_le_lem_48 (x := D.zmod_eq_of_measurable_lem_2 γ e) (y := D.zmod_eq_of_measurable_lem_2 (fun μ => ρ - γ μ) e)
    (fun a => by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact convex_measure_le_of_zmod_lem_72 D hγ' he he.1 (convex_measure_prop_lem_1122 hfix a))
  rw [prod_prop_lem] at matrix_linear_eq_lem_10524
  have h_step_hyp_28838 := convex_measure_eq_lem_5534 (W := W) he.1
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (W.M.Sub Unit) = 1 := by rw [← FilteredRingGrading.convex_measure_eq_lem_3834 (IsMvpolyPolyIdealEqZeroPred12 W e), h_step_hyp_28838]; simp
  have h_eq_hyp_2926 : ∀ x : W.M.F, IsProbabilityMeasure x.schemes_curves_eq_lem_2 := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [FilteredRingGrading.convex_measure_eq_lem_3834, h_sum_hyp_258])
  have h_eq_hyp_8354 : ∀ x : W.M.F, ConvexMeasureConeNs14 x → ∫ t, t ∂x.schemes_curves_eq_lem_2 = 0 := fun x hx => ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem hx
  refine integrable_abs_eq_of_exp_lem (μ := (D.zmod_eq_of_measurable_lem_2 γ e).schemes_curves_eq_lem_2) (μ' := (ρ • IsMvpolyPolyIdealEqZeroPred12 W e).schemes_curves_eq_lem_2) ?_ ?_ ?_
    matrix_linear_eq_lem_10524 n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (FilteredRingGrading.integrable_eq_lem_210 _ _)
  · intro s
    rw [FilteredRingGrading.abs_eq_lem_1474, h_step_hyp_28838, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [h_eq_hyp_8354 _ ((ConvexMeasureNs90.convex_measure_eq_lem_1910 D hγ).coreArithmeticDef_824 e he), h_eq_hyp_8354 _ (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem convex_measure_eq_lem_2966 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {f : Ω → ℝ} (convexMeasureDef_866 : Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ e)) :
    ConvexMeasureNs2174 ν f :=
  ⟨Φ.measurable_exp_eq_of_cont_lem_2 convexMeasureDef_866, fun n => (FilteredRingGrading.Flat.integrable_eq_lem_170 convexMeasureDef_866 (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.integrable_abs_eq_lem_10 hγ he n)⟩

end ConvexMeasureNs90

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
