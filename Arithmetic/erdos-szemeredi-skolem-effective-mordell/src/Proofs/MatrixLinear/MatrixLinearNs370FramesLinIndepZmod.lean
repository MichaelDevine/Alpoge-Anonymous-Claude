module

public import Proofs.ConvexMeasure.MatrixLinearNs370ProductsConvexMeasureEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ZmodMem30

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

section CoreArithmeticNs2430
variable (D : ConvexMeasureNs90 W) {e e' : towerBound → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem lin_indep_zmod_eq_lem_10 (ι : ℕ ↪ ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs1134 (sum_eq_lem_32 p ι d) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem convex_measure_eq_lem_1430 (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : ConvexMeasureConeNs18 u) : (D.B ι).ConvexMeasureNs1268 u := by
  refine (D.B ι).convex_measure_prop_lem_204 (fun d hd => ?_) fun φ hφ => ?_
  · have deriv_norm_eventually_lem := lin_indep_zmod_eq_lem_10 ι hd
    rw [D.link ι 1 d (ConvexMeasureNs1140.const 1) hd, D.one _ deriv_norm_eventually_lem, convex_measure_eq_lem_500,
      (convex_measure_eq_lem_3042 deriv_norm_eventually_lem.1).convex_measure_eq_zero_lem_634 ((convex_measure_eq_lem_6708 deriv_norm_eventually_lem.1).convex_measure_eq_lem_4508 deriv_norm_eventually_lem.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (IsZmodEqZeroPred6 ι i φ) (IsZmodLePred12 p ι i : Set CombinatoricsGraphNs16) := fun _ _ e =>
      funext fun d => matrix_linear_prop_of_supp_zmod_lem_2 ι d.2.1 e
    let B := WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 p ι i)
    have on : B.ArtinGaloisNs2186 (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodEqZeroPred6 ι i φ)) := (convex_measure_eq_lem_6708 ⟨_, dep⟩).on (convex_measure_iff_lem_274.1 dep)
    have neg : B.mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W (IsZmodLePred12 p ι i) := one_smul _ _
    have coreArithmeticDef_824 := (convex_measure_prop_lem_938 B.matrix_linear_eq_lem_3368 ⟨B.coreArithmeticDef_824.1, B.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩ ⟨B.coreArithmeticDef_824.2, B.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩ (convex_measure_eq_lem_3042 ⟨_, dep⟩)
      (WittSubspaceNs122.convex_measure_eq_lem_4804 on) 1).2
    rw [one_smul] at coreArithmeticDef_824
    rw [D.prop_fld_2194 ι φ i hi hφ.1, ← neg, convex_measure_eq_lem_500, coreArithmeticDef_824.convex_measure_eq_zero_lem_634 ((closed_abs_eq_lem_8 B).1.box _ on _ B.matrix_linear_eq_lem_3086.2).convex_measure_eq_lem_4508 hu]

omit [W.IsDense] in
private theorem lin_indep_zmod_prop_lem_10 :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem core_arithmetic_mem_lem_204 (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) : ∃ (g : convexMeasureDef_312) (B : ConvexMeasureNs198 p W.M), B.m = D.m ∧
    (∀ u, ConvexMeasureConeNs18 u → B.ConvexMeasureNs1268 u) ∧ ∀ γ, ConvexMeasureNs1140 p γ → ∀ C s, zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s =
      g • zmodDef_6 p C (fun v => B.F γ (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 p 0) (artinGaloisDef_50 p 1)) := prime_integral_eq_lem.1 (by
    convert convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : convex_measure_eq_lem_1760 g (artinGaloisDef_50 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : convex_measure_eq_lem_1760 g (artinGaloisDef_50 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.matrix_linear_eq_lem_6890 ι, fun u => convex_measure_eq_lem_1430 D ι, fun γ hγ C s => ?_⟩
  rw [abs_mem_of_zmod_lem_2]
  refine convex_measure_eq_lem_7684 (fun v _ => ?_) s
  have line : sum_eq_lem_32 p ι (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = absZmodDef_14 (artinGaloisDef_50 p 0) (artinGaloisDef_50 p 1) v := by
    cases v with
    | infty => exact matrix_linear_eq_lem_716 ι 1
    | coe s => simp only [absZmodDef_44, absZmodDef_14, zmod_eq_lem_1160, norm_eq_lem_112, matrix_linear_eq_lem_716, ZMod.natCast_zmod_val]; rfl
  have ne : absZmodDef_44 p (Finsupp.single 0 1 : ArtinGaloisStruct14 p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [absZmodDef_44]
    | coe s => exact fun h => by simpa [absZmodDef_44] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hc v).1).1]
  cases v <;> rfl

variable (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) (hγ : ConvexMeasureNs1140 p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem integral_eq_lem_434 : norm_integral_eq_of_measurable_lem (zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s) ^ 2 =
    ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := core_arithmetic_mem_lem_204 D he
  rw [h γ hγ, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3466, convex_measure_eq_zero_lem_266, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose_spec.2.2 _ B _ _ lin_indep_zmod_prop_lem_10 γ hγ, hm]
theorem matrix_linear_eq_lem_6548 (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 (γ + γ') (absZmodDef_14 e e' v)) s =
      zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s ⊞₂ zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ' (absZmodDef_14 e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := core_arithmetic_mem_lem_204 D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.convex_measure_eq_of_zmod_lem_384 lin_indep_zmod_prop_lem_10 hγ hγ' h0, convex_measure_eq_lem_3814]
theorem matrix_linear_eq_lem_8998 : ConvexMeasureConeNs14 (zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s) := by
  classical
  obtain ⟨g, B, -, abs_le_lem_984, h⟩ := core_arithmetic_mem_lem_204 D he
  rw [h γ hγ]
  refine ConvexMeasureConeNs14.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [zmod_eq_zero_lem_16, convex_measure_eq_zero_lem_578]
  have := (B.convex_measure_eq_of_zmod_lem_48 lin_indep_zmod_prop_lem_10 hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [abs_le_lem_984 u hu, B.abs_ne_zero_lem_122.cone.zero]) s).2
  rw [combinatorics_graph_eq_of_zmod_lem_150 ha fun v _ core_arithmetic_eq_lem_15176 => ite_eq_right core_arithmetic_eq_lem_15176, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem matrix_linear_eq_of_zmod_lem_78 (v : OnePoint (ZMod p)) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) :=
  ((D.eqv γ hγ).polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((matrix_linear_prop_of_zmod_lem_22 he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem matrix_linear_eq_lem_13894 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s) :=
  (card_abs_zmod_mem_lem _).fib C _ s fun v _ => matrix_linear_eq_of_zmod_lem_78 D he hγ v
theorem abs_zmod_eq_lem_10 : D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' s) ⊞₂ D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_26 e e' s) = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ e' := by
  cases s with
  | infty => exact convex_measure_eq_lem_5090 _ _
  | coe s =>
    simpa only [absZmodDef_14, absZmodDef_26, nsmul_eq_mul] using
      Le.polynomial_rings_eq_zero_lem_4 (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end CoreArithmeticNs2430

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem ConvexMeasureNs612.matrix_linear_mem_of_zmod_lem_22 {D : ConvexMeasureNs90 W} {E₁ E₂ : towerBound → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : ConvexMeasureNs612 D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) : MatrixLinearNs370.convexMeasureDef_818 D n γ E₁ ∈ 𝒦 ∧ MatrixLinearNs370.convexMeasureDef_818 D n γ E₂ ∈ 𝒦 :=
  ⟨h.convexMeasureDef_818 hγ 0, h.convexMeasureDef_818 hγ 1⟩
def zmodMatrixAbsDef (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def primeZmodZmodDef_4 (E₁ E₂ : towerBound → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : towerBound → ZMod (p ^ n) :=
  IsBijZmodZmodLtPred (zmodMatrixAbsDef _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem matrix_det_lt_of_zmod_lem (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (zmodMatrixAbsDef R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [zmodMatrixAbsDef]
omit [Fact p.Prime] in
theorem matrix_linear_eq_of_zmod_lem_134 {R : Type} [CommRing R] (E₁ E₂ : towerBound → R) (s : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 (zmodMatrixAbsDef R s 0) ![E₁, E₂] = absZmodDef_14 E₁ E₂ s ∧ matrix_linear_prop_of_mvpoly_poly_lem_16 (zmodMatrixAbsDef R s 1) ![E₁, E₂] = absZmodDef_26 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, absZmodDef_14, absZmodDef_26]

variable (E₁ E₂ : towerBound → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem matrix_linear_eq_lem_4832 (i : ℕ) (α : Fin 2) :
    zmodZmodDef_18 i (zmodMatrixAbsDef _ s α) ![E₁, E₂] = matrix_linear_prop_of_mvpoly_poly_lem_16 (zmodMatrixAbsDef _ s α) ![zmodZmodDef_58 p i ∘ E₁, zmodZmodDef_58 p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, zmod_eq_lem_938]
theorem matrix_linear_eq_lem_1040 {i : ℕ} (hi : i < n + 1) :
    zmodZmodDef_58 p i ∘ primeZmodZmodDef_4 E₁ E₂ s = absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) s := by
  rw [primeZmodZmodDef_4, convex_measure_eq_of_zmod_lem_206 _ _ hi, matrix_linear_eq_lem_4832, (matrix_linear_eq_of_zmod_lem_134 _ _ s).1]
omit [Fact p.Prime] in
theorem matrix_linear_lt_lem_170 (i : ℕ) : zmodZmodDef_58 p i ∘ absZmodDef_26 E₁ E₂ s = absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) s := by
  cases s <;> rfl
private theorem matrix_linear_eq_lem_12556 :
    (fun α => IsBijZmodZmodLtPred (zmodMatrixAbsDef _ s α) ![E₁, E₂]) = ![primeZmodZmodDef_4 E₁ E₂ s, absZmodDef_26 E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (bij_zmod_eq_lem_2 _).1 (funext fun i => ?_)⟩)
  have := convex_measure_eq_of_zmod_lem_206 (zmodMatrixAbsDef _ s 1) ![E₁, E₂] i.2
  rw [matrix_linear_eq_lem_4832, (matrix_linear_eq_of_zmod_lem_134 _ _ s).2, ← matrix_linear_lt_lem_170] at this
  exact congrFun this ω
theorem matrix_linear_eq_lem_7986 : ConvexMeasureFramesNs2 ![E₁, E₂] ![primeZmodZmodDef_4 E₁ E₂ s, absZmodDef_26 E₁ E₂ s] :=
  matrix_linear_eq_lem_12556 E₁ E₂ s ▸ convex_measure_eq_of_matrix_zmod_lem_2 _ (matrix_det_lt_of_zmod_lem _ s)

variable {E₁ E₂} {D : ConvexMeasureNs90 W} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
include hE
theorem matrix_linear_lt_lem_194 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (primeZmodZmodDef_4 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) :=
  prime_integral_eq_lem.1 ((matrix_linear_eq_lem_7986 E₁ E₂ s).deriv_norm_eventually_lem (prime_integral_eq_lem.2 hE))
theorem matrix_linear_eq_lem_556 {i : ℕ} (hi : i < n + 1) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  exact convex_measure_iff_lem_102.2 ⟨h₁.comp (zmod_eq_lem_1084 hi), h₂.comp (zmod_eq_lem_1084 hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem matrix_linear_prop_lem_2094 (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    {x y : W.M.F} (hx : ConvexMeasureConeNs2 (absZmodDef_14 E₁ E₂ s) x) (hy : ConvexMeasureConeNs2 (absZmodDef_26 E₁ E₂ s) y)
    (IsCombinatoricsGraphLePred60 : MatrixLinearExpansionNs (matrixDerivDef_4 W _ (absZmodDef_14 E₁ E₂ s)) x (convexMeasureDef_818 D _ γ (absZmodDef_14 E₁ E₂ s)))
    (ny : MatrixLinearExpansionNs (matrixDerivDef_4 W _ (absZmodDef_26 E₁ E₂ s)) y (convexMeasureDef_818 D _ γ' (absZmodDef_26 E₁ E₂ s))) :
    MatrixLinearExpansionNs (zmodDef_30 W _ ![E₁, E₂]) (x ⊞₂ y) (convexMeasureDef_818 D _ γ (primeZmodZmodDef_4 E₁ E₂ s) ⊞₂ convexMeasureDef_818 D _ γ' (absZmodDef_26 E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := matrix_linear_eq_of_zmod_lem_134 E₁ E₂ s
  have := convex_measure_eq_of_matrix_zmod_lem_12 (D := D) (prime_integral_eq_lem.2 hE) (matrix_det_lt_of_zmod_lem _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ IsCombinatoricsGraphLePred60, l₁ ▸ ny⟩) hp
  rwa [core_arithmetic_eq_lem_11726, core_arithmetic_eq_lem_11726, congrFun (matrix_linear_eq_lem_12556 E₁ E₂ s) 1] at this
theorem matrix_linear_eq_lem_5434 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, ConvexMeasureNs1140 p (δ i)) :
    convexMeasureDef_818 D _ δ (primeZmodZmodDef_4 E₁ E₂ s) ⊞₂ convexMeasureDef_818 D _ δ (absZmodDef_26 E₁ E₂ s) = convexMeasureDef_818 D _ δ E₁ ⊞₂ convexMeasureDef_818 D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : towerBound → ZMod (p ^ (n + 1))}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L₁ L₂) → convexMeasureDef_818 D _ δ L₁ ⊞₂ convexMeasureDef_818 D _ δ L₂ =
      core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i => D.zmod_eq_of_measurable_lem_2 (δ i) (zmodZmodDef_58 p i ∘ L₁) ⊞₂ D.zmod_eq_of_measurable_lem_2 (δ i) (zmodZmodDef_58 p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 hL)
    exact (h.flat.convex_measure_eq_lem_5844 (fun i hi => h.zmod_eq_of_measurable_lem_2 (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.zmod_eq_of_measurable_lem_2 (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (matrix_linear_lt_lem_194 s hE)]
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  rw [matrix_linear_eq_lem_1040 _ _ _ (Finset.mem_range.1 hi), matrix_linear_lt_lem_170,
    abs_zmod_eq_lem_10 D (matrix_linear_eq_lem_556 hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end PlacedTensorLiouville.MatrixLinearNs370
