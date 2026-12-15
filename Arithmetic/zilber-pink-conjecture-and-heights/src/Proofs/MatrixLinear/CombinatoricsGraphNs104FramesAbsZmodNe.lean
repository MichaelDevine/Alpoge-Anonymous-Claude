module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ProductsConvexMeasureEq

public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (core_arithmetic_eq_lem_17486)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (core_arithmetic_eq_lem_11726 zmod_eq_zero_lem_16 combinatorics_graph_eq_of_zmod_lem_150 matrix_linear_prop_of_zmod_lem_22)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

private theorem abs_zmod_ne_zero_lem_2 (v : OnePoint (ZMod p)) : absZmodDef_44 p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [absZmodDef_44, e] using congrArg (fun f : ArtinGaloisStruct14 p => (f 0, f 1)) h

private theorem matrix_linear_eq_of_zmod_lem_160 (v : OnePoint (ZMod p)) : absZmodDef_14 (sum_eq_lem_32 p (.refl ℕ) (e p 0))
    (sum_eq_lem_32 p (.refl ℕ) (e p 1)) v = sum_eq_lem_32 p (.refl ℕ) (absZmodDef_44 p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [absZmodDef_14, absZmodDef_44, zmod_eq_lem_1160, norm_eq_lem_112]

omit [W.IsDense] in
private theorem matrix_linear_eq_of_zmod_lem_116 (D : ConvexMeasureNs90 W) {a b : towerBound → ZMod p} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 a b)) :
    ∃ g : convexMeasureDef_312, ∀ γ, ConvexMeasureNs1140 p γ → ∀ v, D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 a b v) =
      g • (D.B (.refl ℕ)).F γ (absZmodDef_44 p (e p 0) (e p 1) v) := by
  have h0 := ConvexMeasureNs524.matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := .refl ℕ) (ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 (p := p))
  obtain ⟨g, ha, hb⟩ :=
    CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h0.1 h.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (abs_zmod_ne_zero_lem_2 v),
    D.eqv γ hγ g _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (abs_zmod_ne_zero_lem_2 v)), ← matrix_linear_eq_of_zmod_lem_160 v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem matrix_linear_prop_lem_1008 (D : ConvexMeasureNs90 W) {u : W.M.F} (hu : ConvexMeasureConeNs18 u) :
    (D.B (.refl ℕ)).ConvexMeasureNs1268 u := by
  refine (D.B _).convex_measure_prop_lem_204 (fun d hd => ?_) fun φ hφ => ?_
  · have hf := ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (ι := .refl ℕ) hd
    rw [D.link _ 1 d ConvexMeasureNs524.convex_measure_eq_lem_5646 hd, convex_measure_eq_lem_500, ((D.convex_measure_eq_lem_1910 ConvexMeasureNs524.convex_measure_eq_lem_5646).coreArithmeticDef_824 _ hf).convex_measure_eq_zero_lem_634
      (((D.eqv 1 ConvexMeasureNs524.convex_measure_eq_lem_5646).polynomial_rings_exists_lem hf).convex_measure_eq_lem_4508 hf.1) hu]
  · obtain ⟨n, hn⟩ := (ConvexMeasureNs524.matrix_linear_eventually_lem_16 hφ).exists
    rw [show (D.B _).H 1 φ = ConvexMeasureNs524.IsMatrixLinearIffPred128 W (.refl ℕ) (Finset.range n) φ from
      D.prop_fld_2194 _ φ n (ConvexMeasureNs524.matrix_linear_iff_lem_1176.1 hn) hφ.1, convex_measure_eq_lem_500,
      (ConvexMeasureNs524.matrix_linear_eq_lem_6498 _ φ).convex_measure_eq_zero_lem_634 ⟨_, ConvexMeasureNs524.matrix_linear_eq_lem_12910 _ φ⟩ hu]

section CoreArithmeticNs2430

variable (D : ConvexMeasureNs90 W) {e e' : towerBound → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) (hγ : ConvexMeasureNs1140 p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem integral_eq_lem_434 : norm_integral_eq_of_measurable_lem (zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s) ^ 2 =
    ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_of_zmod_lem_116 D he
  simp only [hg γ hγ, ← abs_mem_of_zmod_lem_2]
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3466, convex_measure_eq_zero_lem_266, ← D.matrix_linear_eq_lem_6890 (.refl ℕ)]
  exact (integrable_lin_indep_eq_zero_of_zmod_lem C).choose_spec.2.2 _ _ _ _ ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 γ hγ s

theorem matrix_linear_eq_lem_6548 (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 (γ + γ') (absZmodDef_14 e e' v)) s =
      zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s ⊞₂
        zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ' (absZmodDef_14 e e' v)) s := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_of_zmod_lem_116 D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← abs_mem_of_zmod_lem_2]
  rw [(D.B _).convex_measure_eq_of_zmod_lem_384 ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 hγ hγ' h0, convex_measure_eq_lem_3814]

theorem matrix_linear_eq_lem_8998 : ConvexMeasureConeNs14 (zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := matrix_linear_eq_of_zmod_lem_116 D he
  simp only [hg γ hγ, ← abs_mem_of_zmod_lem_2]
  refine ConvexMeasureConeNs14.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [zmod_eq_zero_lem_16, convex_measure_eq_zero_lem_578]
  have h := ((D.B _).convex_measure_eq_of_zmod_lem_48 ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [matrix_linear_prop_lem_1008 D hu, (D.B _).abs_ne_zero_lem_122.cone.zero]) s).2
  rw [combinatorics_graph_eq_of_zmod_lem_150 hC (fun v _ core_arithmetic_eq_lem_15176 => ite_eq_right_iff.2 fun h => absurd h core_arithmetic_eq_lem_15176),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem matrix_linear_eq_of_zmod_lem_78 (v : OnePoint (ZMod p)) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) :=
  ((D.eqv γ hγ).polynomial_rings_exists_lem ((matrix_linear_prop_of_zmod_lem_22 he v).1.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((matrix_linear_prop_of_zmod_lem_22 he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem matrix_linear_eq_lem_13894 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v)) s) :=
  (card_abs_zmod_mem_lem (mvpoly_poly_eq_lem_28 e e')).fib C _ s fun v _ => matrix_linear_eq_of_zmod_lem_78 D he hγ v

theorem abs_zmod_eq_lem_10 :
    D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' s) ⊞₂ D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_26 e e' s) = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ e' := by
  obtain ⟨g, hg⟩ := matrix_linear_eq_of_zmod_lem_116 D he
  have core_arithmetic_eq_lem_15176 := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact convex_measure_eq_lem_5090 _ _
  | coe t =>
    have h₀ : D.zmod_eq_of_measurable_lem_2 γ e = _ := (funext fun ω => by simp [absZmodDef_14] :
      absZmodDef_14 e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ core_arithmetic_eq_lem_15176 ((0 : ZMod p) : OnePoint (ZMod p))
    rw [core_arithmetic_eq_lem_15176, show D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_26 e e' (t : OnePoint (ZMod p))) = _ from core_arithmetic_eq_lem_15176 OnePoint.infty, h₀,
      show D.zmod_eq_of_measurable_lem_2 γ e' = _ from core_arithmetic_eq_lem_15176 OnePoint.infty, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![MatrixLinearNs370.e p 0, t • MatrixLinearNs370.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (ConvexMeasureNs524.lin_indep_zmod_eq_lem_4 (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [absZmodDef_44]
    rw [← (D.B _).convex_measure_ne_zero_of_zmod_lem_2 hγ ht (MatrixLinearNs370.e p 1), (D.B _).convex_measure_eq_of_lin_indep_zmod_lem_2 hγ hind, zero_smul, add_zero]

end CoreArithmeticNs2430

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem ConvexMeasureNs612.matrix_linear_mem_of_zmod_lem_22 {D : ConvexMeasureNs90 W} {E₁ E₂ : towerBound → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : ConvexMeasureNs612 D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) :
    MatrixLinearNs370.convexMeasureDef_818 D n γ E₁ ∈ 𝒦 ∧ MatrixLinearNs370.convexMeasureDef_818 D n γ E₂ ∈ 𝒦 :=
  ⟨h.convexMeasureDef_818 hγ 0, h.convexMeasureDef_818 hγ 1⟩

def zmodMatrixAbsDef (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def primeZmodZmodDef_4 (E₁ E₂ : towerBound → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : towerBound → ZMod (p ^ n) :=
  IsBijZmodZmodLtPred (zmodMatrixAbsDef _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem matrix_det_lt_of_zmod_lem (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (zmodMatrixAbsDef R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [zmodMatrixAbsDef]

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_zmod_lem_134 {R : Type} [CommRing R] (E₁ E₂ : towerBound → R) (s : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 (zmodMatrixAbsDef R s 0) ![E₁, E₂] = absZmodDef_14 E₁ E₂ s ∧
      matrix_linear_prop_of_mvpoly_poly_lem_16 (zmodMatrixAbsDef R s 1) ![E₁, E₂] = absZmodDef_26 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, absZmodDef_14, absZmodDef_26]

variable (E₁ E₂ : towerBound → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem matrix_linear_eq_lem_1040 {i : ℕ} (hi : i < n + 1) :
    zmodZmodDef_58 p i ∘ primeZmodZmodDef_4 E₁ E₂ s = absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) s := by
  rw [primeZmodZmodDef_4, convex_measure_eq_of_zmod_lem_206 _ _ hi]
  funext ω
  cases s with
  | infty => simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, absZmodDef_14, zmod_eq_lem_938]
  | coe x =>
    simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, absZmodDef_14, zmod_eq_lem_938]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem matrix_linear_lt_lem_170 (i : ℕ) :
    zmodZmodDef_58 p i ∘ absZmodDef_26 E₁ E₂ s = absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) s := by
  cases s <;> rfl

private theorem matrix_linear_eq_lem_848 : IsBijZmodZmodLtPred (zmodMatrixAbsDef _ s 1) ![E₁, E₂] = absZmodDef_26 E₁ E₂ s := by
  funext ω
  refine (bij_zmod_eq_lem_2 (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (convex_measure_eq_of_zmod_lem_206 (zmodMatrixAbsDef _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmodMatrixAbsDef, absZmodDef_26, zmod_eq_lem_938]

theorem matrix_linear_eq_lem_7986 : ConvexMeasureFramesNs2 ![E₁, E₂] ![primeZmodZmodDef_4 E₁ E₂ s, absZmodDef_26 E₁ E₂ s] := by
  convert convex_measure_eq_of_matrix_zmod_lem_2 ![E₁, E₂] (matrix_det_lt_of_zmod_lem _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (matrix_linear_eq_lem_848 E₁ E₂ s).symm]

variable {E₁ E₂} {D : ConvexMeasureNs90 W} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))

include hE

theorem matrix_linear_lt_lem_194 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (primeZmodZmodDef_4 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) :=
  prime_integral_eq_lem.1 ((matrix_linear_eq_lem_7986 E₁ E₂ s).deriv_norm_eventually_lem (prime_integral_eq_lem.2 hE))

theorem matrix_linear_eq_lem_556 {i : ℕ} (hi : i < n + 1) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) :=
  (combinatorics_graph_lt_lem_636 (prime_integral_eq_lem.2 hE)).comp (convex_measure_prop_of_surj_lem_8
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun idealDef_14 => ⟨fun a => if a.1 = 0 then idealDef_14.1 else idealDef_14.2, by simp⟩)

theorem matrix_linear_prop_lem_2094 (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i))
    (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) {x y : W.M.F} (hx : ConvexMeasureConeNs2 (absZmodDef_14 E₁ E₂ s) x)
    (hy : ConvexMeasureConeNs2 (absZmodDef_26 E₁ E₂ s) y)
    (IsCombinatoricsGraphLePred60 : MatrixLinearExpansionNs (matrixDerivDef_4 W _ (absZmodDef_14 E₁ E₂ s)) x (convexMeasureDef_818 D _ γ (absZmodDef_14 E₁ E₂ s)))
    (ny : MatrixLinearExpansionNs (matrixDerivDef_4 W _ (absZmodDef_26 E₁ E₂ s)) y (convexMeasureDef_818 D _ γ' (absZmodDef_26 E₁ E₂ s))) :
    MatrixLinearExpansionNs (zmodDef_30 W _ ![E₁, E₂]) (x ⊞₂ y)
      (convexMeasureDef_818 D _ γ (primeZmodZmodDef_4 E₁ E₂ s) ⊞₂ convexMeasureDef_818 D _ γ' (absZmodDef_26 E₁ E₂ s)) := by
  have hl := matrix_linear_eq_of_zmod_lem_134 E₁ E₂ s
  simpa only [core_arithmetic_eq_lem_11726, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    matrix_linear_eq_lem_848, primeZmodZmodDef_4] using convex_measure_eq_of_matrix_zmod_lem_12 (D := D) (prime_integral_eq_lem.2 hE)
      (matrix_det_lt_of_zmod_lem _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ IsCombinatoricsGraphLePred60, hl.2 ▸ ny⟩) hp

theorem matrix_linear_eq_lem_5434 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, ConvexMeasureNs1140 p (δ i)) :
    convexMeasureDef_818 D _ δ (primeZmodZmodDef_4 E₁ E₂ s) ⊞₂ convexMeasureDef_818 D _ δ (absZmodDef_26 E₁ E₂ s) =
      convexMeasureDef_818 D _ δ E₁ ⊞₂ convexMeasureDef_818 D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 hE)
  obtain ⟨K₂, h₂⟩ := convex_measure_exists_lem_508 D (prime_integral_eq_lem.2 (matrix_linear_lt_lem_194 s hE))
  have hb {F K} (h : ConvexMeasureNs612 D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.zmod_eq_of_measurable_lem_2 (δ i) (zmodZmodDef_58 p i ∘ F a) ∈ K := h.zmod_eq_of_measurable_lem_2 (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.convex_measure_eq_lem_5844 (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((convex_measure_eq_lem_5068 fun i hi => ?_).trans (h₁.flat.convex_measure_eq_lem_5844 (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [matrix_linear_eq_lem_1040 E₁ E₂ s (Finset.mem_range.1 hi), matrix_linear_lt_lem_170]
  exact abs_zmod_eq_lem_10 D (matrix_linear_eq_lem_556 hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
