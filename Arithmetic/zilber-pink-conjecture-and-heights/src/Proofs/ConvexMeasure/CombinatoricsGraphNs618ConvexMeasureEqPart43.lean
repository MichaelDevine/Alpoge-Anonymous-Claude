module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodMem34
public import Proofs.MatrixLinear.CombinatoricsGraphNs104BijZmodEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

theorem convex_measure_eq_lem_6586 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : ℕ → X) :
    core_arithmetic_prop_lem_1546 ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show core_arithmetic_prop_lem_1546 ({0, 1} : Finset ℕ) u =
      core_arithmetic_prop_lem_1546 {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold core_arithmetic_prop_lem_1546; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    MatrixLinearNs1332.matrix_linear_eq_lem_3992 (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev convexMeasureDef_406 (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev matrixDef_2 (g : MatrixLinearNs806 p j) (s : OnePoint (ZMod p)) : ArtinGaloisStruct14 p := absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) s

abbrev zmodDef_82 (q y : ConvexMeasureNs1340 W (j + 1)) (g : MatrixLinearNs806 p j) : OnePoint (ZMod p) → W.M.F :=
  convexMeasureDef_462 q y (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))

theorem convex_measure_ne_zero_lem_134 (g : MatrixLinearNs806 p j) (s) : matrixDef_2 g s ≠ 0 := matrix_linear_ne_zero_of_lin_indep_zmod_lem (lin_indep_zmod_eq_lem_8 g) s

theorem MatrixLinearNs606.convex_measure_mem_lem_182 {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) : u ∈ IsAbsExistsPred384 G g :=
  PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs606.convex_measure_mem_lem_12 hu

variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)

abbrev V' (g : MatrixLinearNs806 p j) : O.T.N.F := O.G' (matrix_linear_exists_lem g 0) ⊞₂ O.G' (matrix_linear_exists_lem g 1)

abbrev ArtinGaloisNs1492 (g : MatrixLinearNs806 p j) : O.T.N.F → Prop :=
  CoreArithmeticNs2660 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_336 g 0) (O.G' (matrix_linear_exists_lem g 1)) (O.matrixLinearDef_336 g 1)

include h hG

theorem convex_measure_eq_lem_248 : Eqv (G.up (j + 1)) := (CoreArithmeticNs3170.zmod_lt_lem_36 h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem IsCoreArithmeticEqPred2 (g : MatrixLinearNs806 p j) : CoreArithmeticNs6 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_336 g 0) (O.G' (matrix_linear_exists_lem g 1)) (O.matrixLinearDef_336 g 1) :=
  ⟨O.matrix_linear_eq_lem_804 h hG g 0, O.matrix_linear_eq_lem_804 h hG g 1,
    (O.matrix_linear_eq_lem_804 h hG g 0).convex_measure_iff_lem_44.1 ((O.matrix_linear_eq_zero_lem_436 h hG g 0).2 _ (matrix_linear_prop_lem_2164 (convex_measure_eq_lem_248 h hG) g)).1⟩

theorem convex_measure_eq_lem_7208 (g : MatrixLinearNs806 p j) {γ} (hγ : ConvexMeasureNs1140 p γ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    ArtinGaloisNs1492 O g (O.Z.F γ d) :=
  ⟨(O.matrix_linear_eq_lem_804 h hG g 0).convex_measure_iff_lem_44.1 (O.matrix_linear_eq_zero_lem_1682 h hG hγ g 0 hd).1,
    (O.matrix_linear_eq_lem_804 h hG g 1).convex_measure_iff_lem_44.1 (O.matrix_linear_eq_zero_lem_1682 h hG hγ g 1 hd).1⟩

theorem convex_measure_eq_lem_5446 {y : W.M.F} (hy : MatrixLinearNs1824 p j y) : ArtinGaloisNs1492 O 1 (O.matrixLinearDef_1292 y) :=
  ⟨(O.matrix_linear_eq_lem_804 h hG 1 0).convex_measure_iff_lem_44.1 ((O.matrix_linear_eq_zero_lem_436 h hG 1 0).2 y (MatrixLinearNs1824.IsTensorLiouvilleLtPred hy 0)).1,
    (O.matrix_linear_eq_lem_804 h hG 1 1).convex_measure_iff_lem_44.1 ((O.matrix_linear_eq_zero_lem_436 h hG 1 1).2 y (MatrixLinearNs1824.IsTensorLiouvilleLtPred hy 1)).1⟩

theorem matrix_linear_le_lem_282 (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.matrix_linear_le_lem_282 h hG ϱ

theorem convex_measure_eq_lem_4460 (g : MatrixLinearNs806 p j) : norm_integral_eq_of_measurable_lem (V' O g) ^ 2 = 2 * (j * absDef_16 η) := by
  rw [V', CoreArithmeticNs3666.convex_measure_le_lem_3988, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, O.convex_measure_ne_zero_lem_34 h hG g 0, O.convex_measure_ne_zero_lem_34 h hG g 1]
  change _ + 2 * tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_1292 _) = _
  rw [((O.matrix_linear_eq_zero_lem_436 h hG g 0).2 _ (matrix_linear_prop_lem_2164 (convex_measure_eq_lem_248 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}

abbrev polynomial_rings_prop_of_mvpoly_poly_lem_412 (O : ConvexMeasureNs1798 D η l G) (γ : ℝ → ℝ≥0) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := zmodDef_6 p C fun v => O.Z.F γ (matrixDef_2 g v)

theorem card_zmod_mem_lem (hγ : ConvexMeasureNs1140 p γ) (g : MatrixLinearNs806 p j) (C) (s) : ArtinGaloisNs1492 O g (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s) :=
  (IsCoreArithmeticEqPred2 O h hG g).convex_measure_prop_of_zmod_lem_282 (fun v _ => convex_measure_eq_lem_7208 O h hG g hγ (convex_measure_ne_zero_lem_134 g v)) s

private theorem convex_measure_eq_lem_1264 (g : MatrixLinearNs806 p j) {x : O.T.N.F} (hx : ArtinGaloisNs1492 O g x)
    (hi : ∀ i, tensorLiouvilleDef_126 x (O.G' (matrix_linear_exists_lem g i)) = 0) (c : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * absDef_16 η) + norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_lem_4460 O h hG g, convex_measure_eq_lem_5064,
    (IsCoreArithmeticEqPred2 O h hG g).convex_measure_eq_lem_4278 hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem convex_measure_eq_zero_lem_188 (g : MatrixLinearNs806 p j) (i : ℕ) (s) : tensorLiouvilleDef_126 (O.Z.F γ (matrixDef_2 g s)) (O.G' (matrix_linear_exists_lem g i)) = 0 := by
  have k := O.matrix_linear_eq_zero_lem_1682 h hG hq.convex_measure_ne_zero_lem_166 g i (convex_measure_ne_zero_lem_134 g s)
  have e : tensorLiouvilleDef_126 _ (O.G' (matrix_linear_exists_lem g i)) + tensorLiouvilleDef_126 _ (O.matrixLinearDef_336 g i) = 0 := (O.matrix_linear_eq_lem_804 h hG g i).convex_measure_iff_lem_44.1 k.1
  rw [convex_measure_eq_lem_500 _ (O.matrixLinearDef_336 g i), k.2] at e; linarith

theorem convex_measure_eq_lem_6912 (hq' : O.Lift ϱ γ' q') (g : MatrixLinearNs806 p j) (s) :
    MatrixLinearNs606 G g (convexMeasureDef_406 ϱ) (zmodDef_82 q q' g s) ∧
    O.matrixLinearDef_1292 (zmodDef_82 q q' g s) = O.Z.F γ (matrixDef_2 g s) ⊞₂ O.Z.F γ' (matrixDef_2 g (zmodZmodDef_6 s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := matrix_linear_exists_of_zmod_lem_2 g s
  have val_fld_5684 : zmodDef_82 q q' g s = q (artinGaloisDef_1418 (matrix_linear_exists_lem g' 0)) ⊞₂ q' (artinGaloisDef_1418 (matrix_linear_exists_lem g' 1)) := by
    simp only [zmodDef_82, convexMeasureDef_462, hg'.line, hg'.prop_fld_490]
  have hd₀ : zmodZmodDef_66 (matrix_linear_exists_lem g' 0) ≠ 0 := hg'.prop_fld_2072 ▸ convex_measure_ne_zero_lem_134 g s
  have hd₁ : zmodZmodDef_66 (matrix_linear_exists_lem g' 1) ≠ 0 := hg'.prop_fld_2012 ▸ convex_measure_ne_zero_lem_134 g (zmodZmodDef_6 s)
  have h_ne_zero_hyp_810 := hq.integral_eq_lem_192 h hG g' 0
  have hu₁ := hq'.integral_eq_lem_192 h hG g' 1
  have hw : ∀ i, convexMeasureDef_406 ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨val_fld_5684 ▸ PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs606.congr h hG (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs606.box h hG h_ne_zero_hyp_810 hu₁)
    (matrix_linear_eq_of_submodule_zmod_lem_4 h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [val_fld_5684, O.convex_measure_eq_lem_3826 h hG h_ne_zero_hyp_810.convex_measure_mem_lem_12 hu₁.convex_measure_mem_lem_12, hq.convex_measure_eq_lem_4662 h hG hd₀, hq'.convex_measure_eq_lem_4662 h hG hd₁,
    (IsCoreArithmeticEqPred2 O h hG g').convex_measure_eq_lem_5384 (convex_measure_eq_lem_7208 O h hG g' hq.convex_measure_ne_zero_lem_166 hd₀) (convex_measure_eq_lem_7208 O h hG g' hq'.convex_measure_ne_zero_lem_166 hd₁),
    hg'.prop_fld_2072, hg'.prop_fld_2012]
  congr 2
  simp only [V']
  rw [← O.convex_measure_eq_lem_3826 h hG (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g' 0).convex_measure_mem_lem_12 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g' 1).convex_measure_mem_lem_12,
    ← O.convex_measure_eq_lem_3826 h hG (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g 0).convex_measure_mem_lem_12 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g 1).convex_measure_mem_lem_12,
    hg'.line, hg'.prop_fld_490]
  have key := Le.polynomial_rings_eq_zero_lem_4 (convex_measure_eq_lem_248 h hG) (convex_measure_eq_lem_248 h hG)
    (CoreArithmeticNs3170.zmod_lt_lem_36 h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [absZmodDef_14, absZmodDef_26]; rw [convex_measure_eq_lem_5090]
  | coe s =>
    simp only [absZmodDef_14, absZmodDef_26]
    simpa only [nsmul_eq_mul] using congrArg O.matrixLinearDef_1292 (key s.val (lin_indep_zmod_exists_lem g))

theorem convex_measure_eq_lem_6490 (g : MatrixLinearNs806 p j) (s) :
    MatrixLinearNs606 G g (convexMeasureDef_406 ϱ) (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.matrixLinearDef_1292 (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (matrixDef_2 g s) ⊞₂ ϱ • V' O g := by
  have key := convex_measure_eq_lem_6912 h hG hq (O.matrix_linear_le_lem_282 h hG ϱ) g s
  rwa [integral_ne_zero_lem_4 O.Z (convex_measure_ne_zero_lem_134 g _), convex_measure_eq_lem_2852] at key

theorem card_mem_of_zmod_lem (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ IsAbsExistsPred384 G g ∧
    O.matrixLinearDef_1292 (zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (convex_measure_eq_lem_6490 h hG hq g v).1
  refine ⟨(PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs606.convex_measure_eq_lem_120 h hG C mem s).convex_measure_mem_lem_12, ?_⟩
  show O.T.matrixLinearDef_1292.convexMeasureDef_370 (zmodDef_6 p C _ s) = _
  rw [card_eq_of_zmod_lem_22 h hG O.T C mem s, convex_measure_eq_lem_7684 C s (fun v _ => (convex_measure_eq_lem_6490 h hG hq g v).2)]
  exact (IsCoreArithmeticEqPred2 O h hG g).card_eq_of_zmod_lem_26 (fun v _ => convex_measure_eq_lem_7208 O h hG g hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, MatrixLinearNs1824 p j (y v)) (s) :
    zmodDef_6 p C (fun v => zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ zmodDef_6 p C y s := by
  have T := IsCoreArithmeticEqPred2 O h hG 1
  have h_lt_hyp_1158 := fun v => convex_measure_eq_lem_7208 O h hG 1 hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 (1 : MatrixLinearNs806 p j) v)
  have matrix_linear_eventually_of_submodule_lem_4 := fun v core_arithmetic_eq_lem_15176 => convex_measure_eq_lem_5446 O h hG (hy v core_arithmetic_eq_lem_15176)
  have IsMatrixLinearLePred76 := fun v (_ : v ∈ C) => (convex_measure_eq_lem_6490 h hG hq 1 v).1
  have my := fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_1776 h hG 1 (hy v core_arithmetic_eq_lem_15176)
  have h_eq_hyp_4884 := fun v core_arithmetic_eq_lem_15176 => MatrixLinearNs606.box h hG (IsMatrixLinearLePred76 v core_arithmetic_eq_lem_15176) (my v core_arithmetic_eq_lem_15176)
  have e : ∀ v ∈ C, O.matrixLinearDef_1292 (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (matrixDef_2 1 v) ⊞₂ O.matrixLinearDef_1292 (y v)) ⊞₂ ϱ • V' O 1 := fun v core_arithmetic_eq_lem_15176 => by
    rw [O.convex_measure_eq_lem_3826 h hG (IsMatrixLinearLePred76 v core_arithmetic_eq_lem_15176).convex_measure_mem_lem_12 (my v core_arithmetic_eq_lem_15176).convex_measure_mem_lem_12, (convex_measure_eq_lem_6490 h hG hq 1 v).2,
      convex_measure_eq_lem_5090 _ (O.matrixLinearDef_1292 (y v)), ← T.convex_measure_eq_lem_18 (matrix_linear_eventually_of_submodule_lem_4 v core_arithmetic_eq_lem_15176) (h_lt_hyp_1158 v), convex_measure_eq_lem_5090 (O.matrixLinearDef_1292 (y v))]
  have fx := MatrixLinearNs606.convex_measure_eq_lem_120 h hG C IsMatrixLinearLePred76 s
  have polynomial_rings_eq_lem_7266 := MatrixLinearNs606.convex_measure_eq_lem_120 h hG C my s
  refine O.zmod_eq_lem_280 h hG (MatrixLinearNs606.convex_measure_eq_lem_120 h hG C h_eq_hyp_4884 s).convex_measure_mem_lem_12 (MatrixLinearNs606.box h hG fx polynomial_rings_eq_lem_7266).convex_measure_mem_lem_12 ?_
  rw [O.convex_measure_eq_lem_3826 h hG fx.convex_measure_mem_lem_12 polynomial_rings_eq_lem_7266.convex_measure_mem_lem_12, (card_mem_of_zmod_lem h hG hq 1 C s).2]
  change O.T.matrixLinearDef_1292.convexMeasureDef_370 _ = _ ⊞₂ O.T.matrixLinearDef_1292.convexMeasureDef_370 _
  rw [card_eq_of_zmod_lem_22 h hG O.T C h_eq_hyp_4884 s, card_eq_of_zmod_lem_22 h hG O.T C my s, convex_measure_eq_lem_7684 C s e]
  show _ = _ ⊞₂ zmodDef_6 p C (fun v => O.matrixLinearDef_1292 (y v)) s
  rw [T.card_eq_of_zmod_lem_26 (z := fun v => O.Z.F γ (matrixDef_2 1 v) ⊞₂ O.matrixLinearDef_1292 (y v))
      (fun v core_arithmetic_eq_lem_15176 => T.zmod_mem_lem_10 (h_lt_hyp_1158 v) (matrix_linear_eventually_of_submodule_lem_4 v core_arithmetic_eq_lem_15176)),
    (O.Z.convex_measure_eq_of_zmod_lem_48 (lin_indep_zmod_eq_lem_8 1) hq.convex_measure_ne_zero_lem_166 C _ (fun v core_arithmetic_eq_lem_15176 => O.matrix_linear_eq_lem_10584 h hG (hy v core_arithmetic_eq_lem_15176)) s).1]
  exact ((congrArg (· ⊞₂ _) (convex_measure_eq_lem_5090 _ _)).trans
    (T.convex_measure_eq_lem_18 (T.convex_measure_prop_of_zmod_lem_282 matrix_linear_eventually_of_submodule_lem_4 s) (card_zmod_mem_lem h hG hq.convex_measure_ne_zero_lem_166 1 C s) _)).trans (convex_measure_eq_lem_5090 _ _)

theorem convex_measure_eq_lem_6354 (g : MatrixLinearNs806 p j) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * absDef_16 η) + norm_integral_eq_of_measurable_lem (O.Z.F γ (matrixDef_2 g s)) ^ 2 := by
  rw [← O.convex_measure_eq_lem_6682, (convex_measure_eq_lem_6490 h hG hq g s).2]
  exact convex_measure_eq_lem_1264 h hG g (convex_measure_eq_lem_7208 O h hG g hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g s))
    (convex_measure_eq_zero_lem_188 h hG hq g · s) ϱ

theorem convex_measure_eq_lem_3802 (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + norm_integral_eq_of_measurable_lem (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s) ^ 2 := by
  rw [← O.convex_measure_eq_lem_6682, (card_mem_of_zmod_lem h hG hq g C s).2, convex_measure_eq_lem_1264 h hG g (card_zmod_mem_lem h hG hq.convex_measure_ne_zero_lem_166 g C s) fun i =>
    convex_measure_eq_zero_of_zmod_lem_44 (O.matrix_linear_eq_lem_804 h hG g i) (fun v _ =>
      ⟨convex_measure_eq_zero_lem_188 h hG hq g i v, (convex_measure_eq_lem_500 _ _).trans (O.matrix_linear_eq_zero_lem_1682 h hG hq.convex_measure_ne_zero_lem_166 g i (convex_measure_ne_zero_lem_134 g v)).2⟩) s]
  push_cast; ring

theorem card_eq_of_zmod_lem_2 (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (matrixDef_2 g s)) := by
  rw [← O.convex_measure_eq_lem_1738 h hG (card_mem_of_zmod_lem h hG hq g C s).1
      ((closed_eq_lem_12 h hG g).1.smul _ _ (convex_measure_eq_lem_6490 h hG hq g s).1.convex_measure_mem_lem_12), (card_mem_of_zmod_lem h hG hq g C s).2,
    O.convex_measure_mem_lem_444, (convex_measure_eq_lem_6490 h hG hq g s).2, convex_measure_eq_lem_5054 (C.card : ℝ≥0), smul_smul,
    ← O.Z.convex_measure_eq_lem_2454 hq.convex_measure_ne_zero_lem_166 _ (convex_measure_ne_zero_lem_134 g s)]
  exact (IsCoreArithmeticEqPred2 O h hG g).convex_measure_eq_lem_7224 ((IsCoreArithmeticEqPred2 O h hG g).convex_measure_prop_of_zmod_lem_282 (fun v _ =>
    convex_measure_eq_lem_7208 O h hG g hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g v)) s)
    (convex_measure_eq_lem_7208 O h hG g (hq.smul h hG (C.card : ℝ≥0)).convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g s)) _

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
