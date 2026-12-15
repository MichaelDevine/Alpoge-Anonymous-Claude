module

public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1212
import Proofs.ConvexMeasure.ConvexMeasureExtNsExtConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs110TendstoEq50

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → MatrixLinearNs2728 p := (witt_subspace_le_of_matrix_zmod_lem ι).choose
structure MatrixLinearGradingNs (ι : ℕ ↪ ℕ) (S T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) where
  E : Ext S T
  E' : Ext S (T.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p ι))
  prop_fld_1270 : ∀ x y t, (∀ᶠ n in atTop, tensorLiouvilleDef_126 (S.src.a.convexMeasureDef_370 (approx p ι n) x) y = t) →
    tensorLiouvilleDef_126 (E'.i.convexMeasureDef_370 x) (E.i.convexMeasureDef_370 y) = t
  prop_fld_1950 : ∀ x y t, (∀ᶠ n in atTop, tensorLiouvilleDef_126 (S.tgt.a.convexMeasureDef_370 (approx p ι n) x) y = t) →
    tensorLiouvilleDef_126 (E'.i'.convexMeasureDef_370 x) (E.i'.convexMeasureDef_370 y) = t
private theorem convex_measure_prop_lem_628 {M Ω : ConvexMeasureNs826.{0} K} (U : TensorLiouvilleNs96 (hyperfilter ℕ) (fun _ => M) Ω) (one : M.mass_2 = 1)
    {x : ℕ → M.F} (hx : CoreArithmeticNs236 (hyperfilter ℕ) (N := fun _ => M) x) (y : M.F) {t : ℝ}
    (h : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (x n) y = t) : tensorLiouvilleDef_126 (U.lim x) (U.lim fun _ => y) = t :=
  tendsto_nhds_unique (U.tendsto_eq_lem_540 (fun _ => one) hx (CoreArithmeticNs236.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e => e.symm))
theorem log_sum_ne_zero_lem (ι : ℕ ↪ ℕ) (S : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) : ∃ T, Nonempty (MatrixLinearGradingNs ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) S
  have hc (g : MatrixLinearNs2728 p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = polynomial_rings_eq_lem_944 p ι g := Nat.hyperfilter_le_atTop
        ((witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := ConvexMeasureExtNs.tensor_liouville_prop_lem_14 ⟨E.U, E.act⟩ (approx p ι) (polynomial_rings_eq_lem_944 p ι) hc
  obtain ⟨j', hj'⟩ := ConvexMeasureExtNs.tensor_liouville_prop_lem_14 ⟨E.U', E.act'⟩ (approx p ι) (polynomial_rings_eq_lem_944 p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x => ?_⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · change T.d.convexMeasureDef_370 (j.convexMeasureDef_370 x) = j'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x)
    rw [(hj x).2, E.tensor_liouville_eq_lem_362 (hj x).1, (hj' _).2]
    simp only [ConvexMeasureNs552.convex_measure_eq_lem_6662]
  · show tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) _ = t
    rw [(hj x).2, E.tensor_liouville_eq_lem_556]; exact convex_measure_prop_lem_628 E.U S.src.one (hj x).1 y h
  · show tensorLiouvilleDef_126 (j'.convexMeasureDef_370 x) _ = t
    rw [(hj' x).2, E.tensor_liouville_eq_lem_164]; exact convex_measure_prop_lem_628 E.U' S.tgt.one (hj' x).1 y h
section IsMatrixLinearExistsPred40
variable {ι : ℕ ↪ ℕ} {O P : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} (i : ConvexMeasureNs142 O.a P.a)
  (j : ConvexMeasureNs142 O.a (P.a.comp (polynomial_rings_eq_lem_944 p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, tensorLiouvilleDef_126 (O.a.convexMeasureDef_370 (approx p ι n) x) y = t) → tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = t)
include h
private theorem convex_measure_eq_lem_2606 {x y} (e : ∀ᶠ n in atTop, O.a.convexMeasureDef_370 (approx p ι n) x = y) :
    j.convexMeasureDef_370 x = i.convexMeasureDef_370 y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy : tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = tensorLiouvilleDef_126 y y := h x y _ (e.mono fun m hm => by rw [hm])
  have hx : tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) (j.convexMeasureDef_370 x) = tensorLiouvilleDef_126 y y :=
    (convex_measure_eq_lem_2520 _ _ x x).trans (hn ▸ (convex_measure_eq_lem_2520 _ _ x x).symm)
  have hy : tensorLiouvilleDef_126 (i.convexMeasureDef_370 y) (i.convexMeasureDef_370 y) = tensorLiouvilleDef_126 y y := convex_measure_eq_lem_2520 _ _ y y
  simp only [tensorLiouvilleDef_126, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem convex_measure_eq_lem_6712 (X : ConvexMeasureNs34 O.a) : (X.convexMeasureDef_358 j).Eqv ((X.convexMeasureDef_358 i).tensor_liouville_le_lem_2 ι) := by
  refine ⟨convex_measure_eq_lem_2606 i j h ?_, convex_measure_eq_lem_2606 i j h ?_⟩ <;> unfold approx
  · filter_upwards [(witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.1 (e p 0)] with n hn
    rw [X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), hn]
  · filter_upwards [(witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.2.1 _ (convex_measure_eq_lem_5268 (p := p) 0)] with n hn
    rw [X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)]
    exact congrArg X.H hn
end IsMatrixLinearExistsPred40
private theorem convex_measure_eq_lem_964 {M : ConvexMeasureNs826.{0} K} (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) :
    tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) y = tensorLiouvilleDef_126 x (a.convexMeasureDef_370 g⁻¹ y) := by
  conv_lhs => rw [← a.convex_measure_eq_lem_2502 y, ← mul_inv_cancel g, a.convex_measure_eq_lem_3448]
  exact convex_measure_eq_lem_2520 _ _ x _
namespace MatrixLinearGradingNs
variable {ι : ℕ ↪ ℕ} {S T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (σ : MatrixLinearGradingNs ι S T)
theorem sum_eq_lem_4 (X : ConvexMeasureNs34 S.src.a) : (X.convexMeasureDef_358 σ.E'.i).Eqv ((X.convexMeasureDef_358 σ.E.i).tensor_liouville_le_lem_2 ι) :=
  convex_measure_eq_lem_6712 σ.E.i σ.E'.i σ.prop_fld_1270 X
theorem convex_measure_ne_zero_lem_22 (X : ConvexMeasureNs34 S.tgt.a) : (X.convexMeasureDef_358 σ.E'.i').Eqv ((X.convexMeasureDef_358 σ.E.i').tensor_liouville_le_lem_2 ι) :=
  convex_measure_eq_lem_6712 σ.E.i' σ.E'.i' σ.prop_fld_1950 X
theorem convex_measure_eq_lem_4796 (X : ConvexMeasureNs34 S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, IsZmodEventuallyPred p n v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F v) (X.H ψ) A) (v ψ)
    (core_arithmetic_eq_lem_15176 : IsZmodEventuallyPred p (ι n) v = 0) (hψ : MatrixLinearNs2146 p ψ) (h' : ψ v ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs2 ((X.convexMeasureDef_358 σ.E.i).F v) ((X.convexMeasureDef_358 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, tensorLiouvilleDef_126 (S.src.a.convexMeasureDef_370 (approx p ι m) (FilteredRingGrading.propIndicator A)) (X.F v) = 0 ∧
      tensorLiouvilleDef_126 (S.src.a.convexMeasureDef_370 (approx p ι m) (FilteredRingGrading.propIndicator A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.2.1 _ (convex_measure_eq_lem_5268 (p := p) n)] with m hm
    generalize (witt_subspace_le_of_matrix_zmod_lem (p := p) ι).choose m = g at hm ⊢
    have abs_sum_le_lem_246 : v ≠ 0 := fun e => h' (by rw [e, map_zero])
    have hw : IsZmodEventuallyPred p n ((g⁻¹ : MatrixLinearNs2728 p).1 v) = 0 := by
      change IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) v = 0
      rw [hm, matrix_linear_eq_lem_5900, core_arithmetic_eq_lem_15176]
    have hw' : IsAbsZmodEqPred2 g⁻¹ ψ ((g⁻¹ : MatrixLinearNs2728 p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : MatrixLinearNs2728 p).1.symm ((g⁻¹ : MatrixLinearNs2728 p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [convex_measure_eq_lem_964, convex_measure_eq_lem_964, X.prop_fld_178 _ _ abs_sum_le_lem_246, X.prop_fld_2368 _ _ hψ]
    exact X.matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 n)) h hw (hψ.IsAbsZmodEqPred2 _) hw'
  have hA : FilteredRingGrading.propIndicator (σ.E'.i.hom.app Unit A) = σ.E'.i.convexMeasureDef_370 (FilteredRingGrading.propIndicator A) := (convex_measure_eq_lem_5996 _ _ A).symm
  change tensorLiouvilleDef_126 _ (σ.E.i.convexMeasureDef_370 _) + tensorLiouvilleDef_126 _ (σ.E.i.convexMeasureDef_370 _) = 0
  rw [hA, σ.prop_fld_1270 _ _ _ (zero.mono fun _ e => e.1),
    σ.prop_fld_1270 _ _ _ (zero.mono fun _ e => e.2), add_zero]
end MatrixLinearGradingNs
def ConvexMeasureNs142.convexMeasureDef_28 {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
    (i : ConvexMeasureNs142 (a.comp (tau_2 p)) b) : ConvexMeasureNs142 a (b.comp (tau_2 p)) where
  hom := i.hom
  matrixLinearDef_900 := i.matrixLinearDef_900
  zmod_eq_lem_226 g ι _ S := by
    have h := i.zmod_eq_lem_226 (tau_2 p g) ι S
    simp only [ConvexMeasureNs1594.comp, matrix_linear_eq_lem_12294] at h
    exact h
def Ext.convexMeasureDef_28 {S T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (E : Ext (S.tensor_liouville_le_lem_2 (tau_2 p)) T) : Ext S (T.tensor_liouville_le_lem_2 (tau_2 p)) :=
  ⟨E.i.convexMeasureDef_28, E.i'.convexMeasureDef_28, E.comm⟩
theorem convex_measure_exists_lem_358 (O : ConvexMeasureNs4 K G) (V : O.M.F) (hV : ∀ g, O.a.convexMeasureDef_370 g V = V) :
    ∃ (O' : ConvexMeasureNs4 K G) (c : ConvexMeasureNs552 O.a O'.a) (V' : O'.M.F),
      ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 V V' ∧ ∀ g, O'.a.convexMeasureDef_370 g V' = V' :=
  ConvexMeasureNs110.convex_measure_exists_lem_358 O V hV
theorem convex_measure_prop_lem_1612 {M N : ConvexMeasureNs826.{0} K} {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V V'} (h : ConvexMeasureNs826.TensorLiouvilleNs98 c V V')
    {x x' : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs x x') (hk : FilteredRingGrading.WittSubspacePointsNs4 x x' V) : FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') ∧
      FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') (c.convexMeasureDef_370 V) ∧ FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') V' :=
  ConvexMeasureNs110.convex_measure_prop_lem_1612 h ho hk
theorem convex_measure_exists_lem_406 (S : MatrixLinearNs1402 K G) (b b' : S.src.M.F) (h : FilteredRingGrading.ConvexMeasureShiftNs (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b'))
    (hb : ∀ g, S.src.a.convexMeasureDef_370 g b = b) (hb' : ∀ g, S.src.a.convexMeasureDef_370 g b' = b') :
    ∃ (T : MatrixLinearNs1402 K G) (E : Ext S T) (c : ConvexMeasureNs552 S.src.a T.src.a),
      ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 b (E.i.convexMeasureDef_370 b') ∧ (∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → c.convexMeasureDef_370 x = E.i.convexMeasureDef_370 x) ∧
      ∀ x, tensorLiouvilleDef_126 (S.d.convexMeasureDef_370 x) (S.d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b → FilteredRingGrading.WittSubspacePointsNs4 (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b') (S.d.convexMeasureDef_370 x) →
        T.d.convexMeasureDef_370 (c.convexMeasureDef_370 x) = E.i'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x) :=
  ConvexMeasureNs110.convex_measure_exists_lem_406 S b b' h hb hb'
theorem matrix_exists_of_card_lem (O : ℕ → ConvexMeasureNs4 K G) (d : ∀ n, ConvexMeasureNs552 (O n).a (O (n + 1)).a) :
    ∃ (Ω : ConvexMeasureNs4 K G) (l : ∀ n, ConvexMeasureNs552 (O n).a Ω.a),
      (∀ n x, (l (n + 1)).convexMeasureDef_370 ((d n).convexMeasureDef_370 x) = (l n).convexMeasureDef_370 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).convexMeasureDef_370 (x m) ∧ y (m + 1) = (d m).convexMeasureDef_370 (y m) ∧ tensorLiouvilleDef_126 (x m) (y m) = t) →
        tensorLiouvilleDef_126 ((l n).convexMeasureDef_370 (x n)) ((l n).convexMeasureDef_370 (y n)) = t :=
  ConvexMeasureExtNs.matrix_exists_of_card_lem O d
theorem convex_measure_exists_lem_478 (S : ℕ → MatrixLinearNs1402 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MatrixLinearNs1402 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  ConvexMeasureExtNs.convex_measure_exists_lem_478 S E

end PlacedTensorLiouville.MatrixLinearNs370
