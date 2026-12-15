import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs2918

theorem sum_le_lem_600 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (s : Finset σ) (x y : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s x) (core_arithmetic_prop_lem_1546 s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem core_arithmetic_eq_of_zmod_lem_212 {k N : ℕ} [NeZero N] {E : towerBound → Fin k → ZMod N} (hE : MatrixLinearNs1134 E) (a : Fin k) :
    MatrixLinearNs1134 fun ω => E ω a :=
  hE.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem core_arithmetic_prop_of_zmod_lem {n N : ℕ} [NeZero N] {E : towerBound → Fin (n + 1) → ZMod N} (hE : MatrixLinearNs1134 E) (i : Fin n) (v : ℤ) :
    MatrixLinearNs1134 (zmodZmodDef_258 E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (convex_measure_prop_of_surj_lem_8 φ surj)

theorem core_arithmetic_lt_lem_764 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_le_lem_540 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ matrix_eq_zero_lem_168 (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast norm_le_lem_540 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem core_arithmetic_ne_lem_154 {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain2 n q) {J : ℝ} (matrix_eq_zero_lem_168 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_le_lem_540 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := norm_le_lem_540 a
  have := norm_le_lem_540 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := core_arithmetic_lt_lem_764 matrix_eq_zero_lem_168 hq norm_le_lem_540 h' hb
    omega
  · have := core_arithmetic_lt_lem_764 matrix_eq_zero_lem_168 hq norm_le_lem_540 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]

theorem core_arithmetic_eq_of_zmod_lem_48 {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    {F : towerBound → Fin n → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) (g : convexMeasureDef_312) : g • IsConvexMeasureLePred18 L n F = IsConvexMeasureLePred18 L n (convex_measure_eq_lem_1760 g F) := by
  rw [IsConvexMeasureLePred18, IsConvexMeasureLePred18, abs_eq_lem_178]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).zmod_lt_lem_36 h (Nat.sub_le n a)).1.eqv g _ (core_arithmetic_eq_of_zmod_lem_212 hF a)]
  rfl

theorem core_arithmetic_le_of_zmod_lem {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l)
    (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hN : CoreArithmeticNs2644 p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : towerBound → ZMod (p ^ n)}
    (hA : MatrixLinearNs1134 A) (hC : MatrixLinearNs1134 C) (hτ : card_abs_prod_le_lem (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (zmodDef_76 η l • (L.G j).up n A) (zmodDef_76 η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).zmod_lt_lem_36 h hj
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) matrix_eq_zero_lem_168
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h_le_hyp_8702 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ matrix_linear_eq_zero_lem_1390 hi 3
    norm_num at this ⊢
    linarith
  have m := log_card_le_lem_302 (convex_measure_eq_lem_2526 r.1.eqv (zmodDef_76 η l)) (val_iff_lem.1 (r.2.2.1.smul (zmodDef_76 η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.artinGaloisDef_934.1.trans hN.artinGaloisDef_934.2.2
  have hlo : (zmodDef_76 η l : ℝ) ≤ l := by
    rw [zmodDef_76, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.val_fld_3528, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.coreArithmeticDef_620
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have convexMeasureDef_642 : (0 : ℝ) ≤ zmodDef_76 η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end CoreArithmeticNs2918

theorem core_arithmetic_le_lem_2694 : CoreArithmeticNs2918 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq norm_le_lem_540 hI hu hA core_arithmetic_eq_lem_15176 hE h_eq_hyp_6382
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h_diff_on_diff_hyp_36 := (c.coreArithmeticDef_324 i).1
  have h_eq_hyp_1020 := (c.coreArithmeticDef_324 i).2
  set g := (c.box i).g v with hg
  have h_eq_hyp_9790 : Renaming g.1 I := by
    refine ((c.box i).core_arithmetic_eq_lem_22754 v).mono ?_
    rw [h_diff_on_diff_hyp_36, h_eq_hyp_1020]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → convex_measure_eq_lem_1760 g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).mvpolyPolyDef_312 v
      rw [h_eq_hyp_1020] at this
      rcases a with ⟨a, matrix_linear_eq_lem_2406⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.combinatorics_graph_eq_of_disjoint_lem_20 ((c.box i).core_arithmetic_eq_lem_22754 v) ?_ (zmod_le_lem_72 _ _)
      rw [h_diff_on_diff_hyp_36, h_eq_hyp_1020, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨CoreArithmeticNs2918.core_arithmetic_ne_lem_154 c hJ1 hq norm_le_lem_540 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        CoreArithmeticNs2918.core_arithmetic_ne_lem_154 c hJ1 hq norm_le_lem_540 ha' a.2.le hi1⟩
  have h_le_hyp_11190 : convex_measure_eq_lem_1760 g (c.X i) = mvpolyPolyDef_12 (c.X i) fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω := by
    have := (c.box i).mvpolyPolyDef_502 v
    rw [h_diff_on_diff_hyp_36, h_eq_hyp_1020] at this
    exact this
  have h_step_hyp_62514 : ∀ a : ℕ, a ≤ n → IsConvexMeasureEqPred184 (c.X a) (IsPrimeLePred116 I) := fun a ha =>
    ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 ((zmod_le_lem_72 _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      IsConvexMeasureEqPred184 (fun ω a => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X (f a))) ω) (IsPrimeLePred116 I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((core_arithmetic_iff_lem_206 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((core_arithmetic_iff_lem_206 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [core_arithmetic_iff_lem_206, core_arithmetic_iff_lem_206, h_step_hyp_62514 _ (hf a) ω ω' e]
  have hB : MatrixLinearNs1134 (zmodZmodDef_258 E i v) := CoreArithmeticNs2918.core_arithmetic_prop_of_zmod_lem hE i v
  have hBI : Indep (zmodZmodDef_258 E i v) (IsPrimeLePred116 I) :=
    ConvexMeasureNs506.convex_measure_eq_lem_6492 h_eq_hyp_6382 fun ω ω' e => by unfold zmodZmodDef_258; rw [e]
  have h_step_hyp_51326 : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) (convex_measure_eq_lem_1760 g⁻¹ (IsPrimeLePred116 I)) := by
    have d : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g (IsPrimeLePred116 I)) (IsPrimeLePred116 I) :=
      ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (CombinatoricsGraphNs104.convex_measure_prop_lem_880 h_eq_hyp_9790 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [convex_measure_exists_lem_26] using CoreArithmeticNs3634.core_arithmetic_exists_lem_398 d g⁻¹
  have hF : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g⁻¹ (zmodZmodDef_258 E i v)) := hB.convex_measure_eq_lem_1760 g⁻¹
  have hFI : Indep (convex_measure_eq_lem_1760 g⁻¹ (zmodZmodDef_258 E i v)) (IsPrimeLePred116 I) := ConvexMeasureNs506.convex_measure_eq_lem_5114 (hBI.convex_measure_eq_lem_1760 g⁻¹) h_step_hyp_51326
  set F' : towerBound → Fin n → ZMod (p ^ n) := fun ω a => convex_measure_eq_lem_1760 g⁻¹ (zmodZmodDef_258 E i v) ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω with h_step_hyp_31882
  have hF' : MatrixLinearNs1134 F' := (ConvexMeasureNs506.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_48 L hP hF' g, CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_48 L hP hF g,
    convex_measure_eq_lem_6624] at key
  have hC : ∀ ω a, convex_measure_eq_lem_1760 g F' ω a = zmodZmodDef_258 E i v ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (convex_measure_eq_lem_6624 g (zmodZmodDef_258 E i v)) ω) a]
    rfl
  have hAU : MatrixLinearNs1134 (zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v) :=
    CoreArithmeticNs2918.core_arithmetic_prop_of_zmod_lem (ConvexMeasureNs506.shift hE h_eq_hyp_6382 (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v ω a) =
      fun ω => convex_measure_eq_lem_1760 g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [zmodZmodDef_258, ha]
  have coeff_ne_zero_of_val_lem : c.name i ≠ c.name (i + 1) := CoreArithmeticNs2918.core_arithmetic_ne_lem_154 c hJ1 hq norm_le_lem_540 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω :=
    ConvexMeasureNs506.convex_measure_eq_lem_5114 (ConvexMeasureNs72.combinatorics_graph_le_lem_1764 coeff_ne_zero_of_val_lem) fun ω ω' e => by simp only [core_arithmetic_iff_lem_206, e]
  have h_eq_hyp_636 := convex_measure_ne_lem_50 (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (norm_le_lem_540 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [core_arithmetic_iff_lem_206]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ω, zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v ω i ≠ convex_measure_eq_lem_1760 g F' ω i →
      core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (c.X i) fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω) ω ≠ core_arithmetic_iff_lem_206 (c.X i) ω + (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω := by
    intro ω coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    rw [hC, h_le_hyp_11190]
    have e1 : core_arithmetic_iff_lem_206 (c.X (i.castSucc : ℕ)) ω = core_arithmetic_iff_lem_206 (c.X i) ω := rfl
    have e2 : core_arithmetic_iff_lem_206 (c.X (i.succ : ℕ)) ω = core_arithmetic_iff_lem_206 (c.X (i + 1)) ω := rfl
    simp only [zmodZmodDef_258, matrixLinearDef_666, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h_ideal_mem_hyp_54 : (0 : ℝ) < q i := by
      have := norm_le_lem_540 i
      exact_mod_cast (by omega : 0 < q i)
    have polynomial_rings_eq_lem_774 := hq i i.2
    have h_lt_hyp_1466 : 0 < J := by linarith
    have matrix_linear_eq_zero_lem_1390 : 0 ≤ J⁻¹ := inv_nonneg.2 h_lt_hyp_1466.le
    have h_le_hyp_11778 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one matrix_linear_eq_zero_lem_1390 h_le_hyp_11778 (by norm_num : 3 ≤ 5)
      have := pow_nonneg matrix_linear_eq_zero_lem_1390 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h_ideal_mem_hyp_54]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (ConvexMeasureNs506.convex_measure_iff_lem_124 matrix_linear_eq_of_mvpoly_poly_lem_12).trans (h_eq_hyp_636.trans bound)
  refine (dist_triangle _ (IsConvexMeasureLePred18 L n (convex_measure_eq_lem_1760 g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((convex_measure_le_lem_2110 _ _ _).trans ((CoreArithmeticNs2918.sum_le_lem_600 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact CoreArithmeticNs2918.core_arithmetic_le_of_zmod_lem L hP hN (Nat.sub_le _ _) (CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_212 hAU i)
    (CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_212 (hF'.convex_measure_eq_lem_1760 g) i) hτ

end Arithmetic2.E.CoreArithmeticNs4020
