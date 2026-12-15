module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart17
public import Proofs.ConvexMeasure.ConvexMeasureNs450ConvexMeasureMem
public import Proofs.MatrixLinear.ConvexMeasureNs450PrimeZmodLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

theorem convex_measure_eq_lem_6586 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : ℕ → X) :
    core_arithmetic_prop_lem_1546 ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [core_arithmetic_prop_lem_1546, e, convex_measure_eq_lem_5090]
abbrev convexMeasureDef_406 (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem abs_zmod_lt_lem_6 (ϱ : ℝ≥0) (i : ℕ) : convexMeasureDef_406 ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev matrixDef_2 (g : MatrixLinearNs806 p j) (s : OnePoint (ZMod p)) : ArtinGaloisStruct14 p := absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) s
abbrev zmodDef_82 (q y : ConvexMeasureNs1340 W (j + 1)) (g : MatrixLinearNs806 p j) : OnePoint (ZMod p) → W.M.F := convexMeasureDef_462 q y (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))
theorem convex_measure_ne_zero_lem_134 (g : MatrixLinearNs806 p j) (s) : matrixDef_2 g s ≠ 0 := matrix_linear_ne_zero_of_lin_indep_zmod_lem (lin_indep_zmod_eq_lem_8 g) s
theorem MatrixLinearNs606.convex_measure_mem_lem_182 {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) : u ∈ IsAbsExistsPred384 G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
abbrev V' (g : MatrixLinearNs806 p j) : O.T.N.F := O.G' (matrix_linear_exists_lem g 0) ⊞₂ O.G' (matrix_linear_exists_lem g 1)
abbrev ArtinGaloisNs1492 (g : MatrixLinearNs806 p j) : O.T.N.F → Prop := CoreArithmeticNs2660 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_336 g 0) (O.G' (matrix_linear_exists_lem g 1)) (O.matrixLinearDef_336 g 1)
include h hG
theorem convex_measure_eq_lem_248 : Eqv (G.up (j + 1)) := (hG.zmod_lt_lem_36 h j.le_succ).1.eqv
theorem IsCoreArithmeticEqPred2 (g : MatrixLinearNs806 p j) : CoreArithmeticNs6 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_336 g 0) (O.G' (matrix_linear_exists_lem g 1)) (O.matrixLinearDef_336 g 1) :=
  ⟨(O.matrix_linear_eq_zero_lem_436 h hG g 0).1, (O.matrix_linear_eq_zero_lem_436 h hG g 1).1,
    ((O.matrix_linear_eq_zero_lem_436 h hG g 0).1.polynomial_rings_iff_lem_330 _).1 ((O.matrix_linear_eq_zero_lem_436 h hG g 0).2 _ (matrix_linear_prop_lem_2164 (convex_measure_eq_lem_248 h hG) g)).1⟩
theorem convex_measure_eq_lem_7208 (g : MatrixLinearNs806 p j) {γ} (hγ : ConvexMeasureNs1140 p γ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ArtinGaloisNs1492 O g (O.Z.F γ d) :=
  ⟨((O.matrix_linear_eq_zero_lem_436 h hG g 0).1.polynomial_rings_iff_lem_330 _).1 (O.matrix_linear_eq_zero_lem_1682 h hG hγ g 0 hd).1,
    ((O.matrix_linear_eq_zero_lem_436 h hG g 1).1.polynomial_rings_iff_lem_330 _).1 (O.matrix_linear_eq_zero_lem_1682 h hG hγ g 1 hd).1⟩
theorem convex_measure_eq_lem_5446 {y : W.M.F} (hy : MatrixLinearNs1824 p j y) : ArtinGaloisNs1492 O 1 (O.matrixLinearDef_1292 y) :=
  ⟨((O.matrix_linear_eq_zero_lem_436 h hG 1 0).1.polynomial_rings_iff_lem_330 _).1 ((O.matrix_linear_eq_zero_lem_436 h hG 1 0).2 _ (MatrixLinearNs1824.IsTensorLiouvilleLtPred hy 0)).1,
    ((O.matrix_linear_eq_zero_lem_436 h hG 1 1).1.polynomial_rings_iff_lem_330 _).1 ((O.matrix_linear_eq_zero_lem_436 h hG 1 1).2 _ (MatrixLinearNs1824.IsTensorLiouvilleLtPred hy 1)).1⟩
theorem matrix_linear_le_lem_282 (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.convex_measure_prop_lem_1486 h hG).smul h hG ϱ
private theorem matrix_linear_eq_lem_5120 (g : MatrixLinearNs806 p j) : V' O g = O.matrixLinearDef_1292 (convexMeasureDef_164 G g {0, 1}) := by
  rw [convexMeasureDef_164, convex_measure_eq_lem_6586]
  exact (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearNs606.convex_measure_mem_lem_182 ((O.convex_measure_prop_lem_1486 h hG).integral_eq_lem_192 h hG g 0))
    (MatrixLinearNs606.convex_measure_mem_lem_182 ((O.convex_measure_prop_lem_1486 h hG).integral_eq_lem_192 h hG g 1))).2.1.symm
theorem convex_measure_eq_lem_4460 (g : MatrixLinearNs806 p j) : norm_integral_eq_of_measurable_lem (V' O g) ^ 2 = 2 * (j * absDef_16 η) := by
  have one : ∀ i, norm_integral_eq_of_measurable_lem (O.G' (matrix_linear_exists_lem g i)) ^ 2 = j * absDef_16 η := fun i => by
    have mem := MatrixLinearNs606.convex_measure_mem_lem_182 ((O.convex_measure_prop_lem_1486 h hG).integral_eq_lem_192 h hG g i)
    rw [← convex_measure_eq_zero_lem_266, (matrix_linear_eq_lem_7658 h hG O.T mem mem).2.2, (O.convex_measure_prop_lem_1486 h hG).prop_fld_1324 _ (matrix_linear_eq_lem_5208 g i), NNReal.coe_one, one_mul]
  rw [convex_measure_le_lem_3988, one, one, ((O.matrix_linear_eq_zero_lem_436 h hG g 0).2 _ (matrix_linear_prop_lem_2164 (convex_measure_eq_lem_248 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}
theorem convex_measure_eq_lem_6912 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : MatrixLinearNs806 p j) (s) : MatrixLinearNs606 G g (convexMeasureDef_406 ϱ) (zmodDef_82 q q' g s) ∧
    O.matrixLinearDef_1292 (zmodDef_82 q q' g s) = O.Z.F γ (matrixDef_2 g s) ⊞₂ O.Z.F γ' (matrixDef_2 g (zmodZmodDef_6 s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := matrix_linear_exists_of_zmod_lem_2 g s
  have m := hq.integral_eq_lem_192 h hG g' 0
  have m' := hq'.integral_eq_lem_192 h hG g' 1
  have ind := lin_indep_zmod_eq_lem_8 g'
  rw [zmodDef_82, convexMeasureDef_462, ← f.line, ← f.prop_fld_490]
  refine ⟨(m.box h hG m').congr h hG (matrix_linear_eq_of_submodule_zmod_lem_4 h hG g' g _ _ f.span ϱ _ _ (abs_zmod_lt_lem_6 ϱ) (abs_zmod_lt_lem_6 ϱ)), ?_⟩
  rw [ConvexMeasureNs1798.matrixLinearDef_1292, (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearNs606.convex_measure_mem_lem_182 m) (MatrixLinearNs606.convex_measure_mem_lem_182 m')).2.1]
  refine (congrArg₂ _ (hq.convex_measure_eq_lem_4662 h hG (ind.ne_zero 0)) (hq'.convex_measure_eq_lem_4662 h hG (ind.ne_zero 1))).trans ?_
  refine ((IsCoreArithmeticEqPred2 O h hG g').convex_measure_eq_lem_5384 (convex_measure_eq_lem_7208 O h hG g' hq.convex_measure_ne_zero_lem_166 (ind.ne_zero 0))
    (convex_measure_eq_lem_7208 O h hG g' hq'.convex_measure_ne_zero_lem_166 (ind.ne_zero 1)) ϱ).trans ?_
  rw [matrix_linear_eq_lem_5120 O h hG, ← matrix_linear_eq_of_submodule_zmod_lem h hG g' g _ _ f.span, ← matrix_linear_eq_lem_5120 O h hG, matrixDef_2, matrixDef_2, ← f.prop_fld_2072, ← f.prop_fld_2012]
  rfl
theorem convex_measure_eq_lem_6490 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (s) :
    MatrixLinearNs606 G g (convexMeasureDef_406 ϱ) (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.matrixLinearDef_1292 (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (matrixDef_2 g s) ⊞₂ ϱ • V' O g := by
  simpa only [integral_ne_zero_lem_4 _ (convex_measure_ne_zero_lem_134 g _), convex_measure_eq_lem_2852] using convex_measure_eq_lem_6912 h hG hq (matrix_linear_le_lem_282 O h hG ϱ) g s
abbrev polynomial_rings_prop_of_mvpoly_poly_lem_412 (O : ConvexMeasureNs1798 D η l G) (γ : ℝ → ℝ≥0) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := zmodDef_6 p C fun v => O.Z.F γ (matrixDef_2 g v)
theorem card_zmod_mem_lem (hγ : ConvexMeasureNs1140 p γ) (g : MatrixLinearNs806 p j) (C) (s) : ArtinGaloisNs1492 O g (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s) :=
  (IsCoreArithmeticEqPred2 O h hG g).convex_measure_prop_of_zmod_lem_282 (fun v _ => convex_measure_eq_lem_7208 O h hG g hγ (convex_measure_ne_zero_lem_134 g v)) s
theorem card_mem_of_zmod_lem (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ IsAbsExistsPred384 G g ∧
    O.matrixLinearDef_1292 (zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (convex_measure_eq_lem_6490 h hG hq g v).1
  refine ⟨MatrixLinearNs606.convex_measure_mem_lem_182 (MatrixLinearNs606.convex_measure_eq_lem_120 h hG C mem s), (card_eq_of_zmod_lem_22 h hG O.T C mem s).trans ?_⟩
  rw [convex_measure_eq_lem_7684 C s fun v _ => (convex_measure_eq_lem_6490 h hG hq g v).2]
  exact (IsCoreArithmeticEqPred2 O h hG g).card_eq_of_zmod_lem_26 (fun v _ => convex_measure_eq_lem_7208 O h hG g hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, MatrixLinearNs1824 p j (y v)) (s) :
    zmodDef_6 p C (fun v => zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ zmodDef_6 p C y s := by
  have T := IsCoreArithmeticEqPred2 O h hG 1
  have IsMatrixLinearLePred76 := fun v => (convex_measure_eq_lem_6490 h hG hq 1 v).1
  have my := fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_1776 h hG 1 (hy v core_arithmetic_eq_lem_15176)
  have h_eq_hyp_4884 := fun v core_arithmetic_eq_lem_15176 => (IsMatrixLinearLePred76 v).box h hG (my v core_arithmetic_eq_lem_15176)
  have h_lt_hyp_1158 := fun v => convex_measure_eq_lem_7208 O h hG 1 hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 (1 : MatrixLinearNs806 p j) v)
  have matrix_linear_eventually_of_submodule_lem_4 := fun v core_arithmetic_eq_lem_15176 => convex_measure_eq_lem_5446 O h hG (hy v core_arithmetic_eq_lem_15176)
  obtain ⟨mem, polynomial_rings_mem_of_has_deriv_deriv_lem⟩ := card_mem_of_zmod_lem h hG hq 1 C s
  have mem' := MatrixLinearNs606.convex_measure_mem_lem_182 (MatrixLinearNs606.convex_measure_eq_lem_120 h hG C my s)
  have label : ∀ v ∈ C, O.matrixLinearDef_1292 (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (matrixDef_2 (1 : MatrixLinearNs806 p j) v) ⊞₂ O.matrixLinearDef_1292 (y v) ⊞₂ ϱ • V' O 1 := fun v core_arithmetic_eq_lem_15176 => by
    rw [ConvexMeasureNs1798.matrixLinearDef_1292, (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearNs606.convex_measure_mem_lem_182 (IsMatrixLinearLePred76 v)) (MatrixLinearNs606.convex_measure_mem_lem_182 (my v core_arithmetic_eq_lem_15176))).2.1, convex_measure_eq_lem_5090,
      convex_measure_eq_lem_5090 (O.Z.F γ _), T.convex_measure_eq_lem_18 (matrix_linear_eventually_of_submodule_lem_4 v core_arithmetic_eq_lem_15176) (h_lt_hyp_1158 v)]
    exact congrArg _ (convex_measure_eq_lem_6490 h hG hq 1 v).2
  refine dist_eq_zero.1 ((matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearNs606.convex_measure_mem_lem_182 (MatrixLinearNs606.convex_measure_eq_lem_120 h hG C h_eq_hyp_4884 s))
    ((closed_eq_lem_12 h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [card_eq_of_zmod_lem_22 h hG O.T C h_eq_hyp_4884 s, convex_measure_eq_lem_7684 C s label, T.card_eq_of_zmod_lem_26 (fun v core_arithmetic_eq_lem_15176 => T.zmod_mem_lem_10 (h_lt_hyp_1158 v) (matrix_linear_eventually_of_submodule_lem_4 v core_arithmetic_eq_lem_15176)),
    (O.Z.convex_measure_eq_of_zmod_lem_48 (lin_indep_zmod_eq_lem_8 1) hq.convex_measure_ne_zero_lem_166 C _ (fun v core_arithmetic_eq_lem_15176 => O.matrix_linear_eq_lem_10584 h hG (hy v core_arithmetic_eq_lem_15176)) s).1,
    (matrix_linear_eq_lem_7658 h hG O.T mem mem').2.1, card_eq_of_zmod_lem_22 h hG O.T C my s, convex_measure_eq_lem_5090 (O.T.matrixLinearDef_1292.convexMeasureDef_370 (zmodDef_6 p C _ s)),
    convex_measure_eq_lem_5090 (zmodDef_6 p C _ s),
    T.convex_measure_eq_lem_18 (T.convex_measure_prop_of_zmod_lem_282 matrix_linear_eventually_of_submodule_lem_4 s) (card_zmod_mem_lem h hG hq.convex_measure_ne_zero_lem_166 1 C s)]
  exact congrArg _ polynomial_rings_mem_of_has_deriv_deriv_lem.symm
private theorem convex_measure_eq_lem_4616 {g : MatrixLinearNs806 p j} {u : W.M.F} (mem : u ∈ IsAbsExistsPred384 G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.matrixLinearDef_1292 u = x ⊞₂ c • V' O g) (hx : ArtinGaloisNs1492 O g x) (matrix_linear_eq_zero_lem_1342 : ∀ i, zmodZmodDef_66 (matrix_linear_exists_lem g i) ≠ 0 → tensorLiouvilleDef_126 x (O.G' (matrix_linear_exists_lem g i)) = 0) :
    norm_integral_eq_of_measurable_lem u ^ 2 = 2 * c ^ 2 * (j * absDef_16 η) + norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, ← (matrix_linear_eq_lem_7658 h hG O.T mem mem).2.2, convex_measure_eq_zero_lem_266, ← ConvexMeasureNs1798.matrixLinearDef_1292, e, convex_measure_le_lem_3988, convex_measure_eq_lem_5064,
    (IsCoreArithmeticEqPred2 O h hG g).convex_measure_eq_lem_4278 hx.1, matrix_linear_eq_zero_lem_1342 0 ((lin_indep_zmod_eq_lem_8 g).ne_zero 0), matrix_linear_eq_zero_lem_1342 1 ((lin_indep_zmod_eq_lem_8 g).ne_zero 1), convex_measure_eq_lem_6884, mul_pow,
    convex_measure_eq_lem_4460 O h hG]
  ring
private theorem convex_measure_eq_zero_lem_46 (hγ : ConvexMeasureNs1140 p γ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    tensorLiouvilleDef_126 (O.Z.F γ d) (O.G' a) = 0 := (convex_measure_eq_lem_500 _ _).trans (((O.matrix_linear_eq_lem_3346 h hG ha).convex_measure_ne_zero_lem_166 hγ).1 _ hd)
theorem convex_measure_eq_lem_6354 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * absDef_16 η) + norm_integral_eq_of_measurable_lem (O.Z.F γ (matrixDef_2 g s)) ^ 2 :=
  convex_measure_eq_lem_4616 h hG (MatrixLinearNs606.convex_measure_mem_lem_182 (convex_measure_eq_lem_6490 h hG hq g s).1) (convex_measure_eq_lem_6490 h hG hq g s).2
    (convex_measure_eq_lem_7208 O h hG g hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g s)) fun _ => convex_measure_eq_zero_lem_46 h hG hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g s)
theorem convex_measure_eq_lem_3802 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + norm_integral_eq_of_measurable_lem (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s) ^ 2 := by
  obtain ⟨mem, polynomial_rings_mem_of_has_deriv_deriv_lem⟩ := card_mem_of_zmod_lem h hG hq g C s
  exact_mod_cast convex_measure_eq_lem_4616 h hG mem polynomial_rings_mem_of_has_deriv_deriv_lem (card_zmod_mem_lem h hG hq.convex_measure_ne_zero_lem_166 g C s) fun i hi =>
    convex_measure_eq_zero_of_zmod_lem_44 (O.matrix_linear_eq_zero_lem_436 h hG g i).1 (fun v _ => ⟨convex_measure_eq_zero_lem_46 h hG hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 g v) hi,
      (convex_measure_eq_lem_500 _ _).trans (O.matrix_linear_eq_zero_lem_1682 h hG hq.convex_measure_ne_zero_lem_166 g i (convex_measure_ne_zero_lem_134 g v)).2⟩) s
theorem card_eq_of_zmod_lem_2 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (zmodDef_6 p C (zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (matrixDef_2 g s)) := by
  obtain ⟨mem, polynomial_rings_mem_of_has_deriv_deriv_lem⟩ := card_mem_of_zmod_lem h hG hq g C s
  obtain ⟨mem', label⟩ := convex_measure_eq_lem_6490 h hG hq g s
  rw [← (matrix_linear_eq_lem_7658 h hG O.T mem (MatrixLinearNs606.convex_measure_mem_lem_182 (mem'.smul h hG _))).1, O.T.convex_measure_mem_lem_444, ← ConvexMeasureNs1798.matrixLinearDef_1292, ← ConvexMeasureNs1798.matrixLinearDef_1292, polynomial_rings_mem_of_has_deriv_deriv_lem, label,
    convex_measure_eq_lem_5054 _ (O.Z.F γ _), smul_smul, ← O.Z.convex_measure_eq_lem_2454 hq.convex_measure_ne_zero_lem_166 _ (convex_measure_ne_zero_lem_134 g s)]
  exact (IsCoreArithmeticEqPred2 O h hG g).convex_measure_eq_lem_7224 (card_zmod_mem_lem h hG hq.convex_measure_ne_zero_lem_166 g C s)
    (convex_measure_eq_lem_7208 O h hG g (hq.convex_measure_ne_zero_lem_166.smul _) (convex_measure_ne_zero_lem_134 g s)) _

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
