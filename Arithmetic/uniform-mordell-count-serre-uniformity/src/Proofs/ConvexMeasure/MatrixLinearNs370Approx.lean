module

public import Proofs.TensorLiouville.MatrixLinearNs370CoreArithmeticNs236
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1212
import Proofs.ConvexMeasure.ConvexMeasureExtNsExtConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs110TendstoEq294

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
  prop_fld_1270 : ∀ x y t, (∀ᶠ n in atTop, tensorLiouvilleDef_126 (S.src.a.convexMeasureDef_370 (approx p ι n) x) y = t) → tensorLiouvilleDef_126 (E'.i.convexMeasureDef_370 x) (E.i.convexMeasureDef_370 y) = t
  prop_fld_1950 : ∀ x y t, (∀ᶠ n in atTop, tensorLiouvilleDef_126 (S.tgt.a.convexMeasureDef_370 (approx p ι n) x) y = t) → tensorLiouvilleDef_126 (E'.i'.convexMeasureDef_370 x) (E.i'.convexMeasureDef_370 y) = t
private theorem convex_measure_eventually_lem_22 (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = zmodDef_72 ι v :=
  (witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.1 v
private theorem convex_measure_eventually_lem_142 (ι : ℕ ↪ ℕ) {φ} (h : MatrixLinearNs2146 p φ) : ∀ᶠ n in atTop, IsAbsZmodEqPred2 (approx p ι n) φ = matrixLinearDef_1534 ι φ :=
  (witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.2.1 φ h
private theorem convex_measure_eventually_lem_6 (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = polynomial_rings_eq_lem_944 p ι g := (witt_subspace_le_of_matrix_zmod_lem ι).choose_spec.2.2.1 g
theorem log_sum_ne_zero_lem (ι : ℕ ↪ ℕ) (S : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) : ∃ T, Nonempty (MatrixLinearGradingNs ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := tensor_liouville_exists_lem_30 (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (convex_measure_eventually_lem_6 (p := p) ι g)
  obtain ⟨j, hj⟩ := ConvexMeasureExtNs.tensor_liouville_prop_lem_14 ⟨E.U, E.act⟩ (approx p ι) (polynomial_rings_eq_lem_944 p ι) conj
  obtain ⟨j', hj'⟩ := ConvexMeasureExtNs.tensor_liouville_prop_lem_14 ⟨E.U', E.act'⟩ (approx p ι) (polynomial_rings_eq_lem_944 p ι) conj
  have comm : ∀ x, T.d.convexMeasureDef_370 (j.convexMeasureDef_370 x) = j'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.tensor_liouville_eq_lem_362 (hj x).1]
    exact congrArg _ (funext fun n => S.d.convex_measure_eq_lem_6662 _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.tensor_liouville_eq_lem_556]
    exact tendsto_nhds_unique (E.U.tendsto_eq_lem_540 (fun _ => S.src.one) (hj x).1 (CoreArithmeticNs236.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.tensor_liouville_eq_lem_164]
    exact tendsto_nhds_unique (E.U'.tendsto_eq_lem_540 (fun _ => S.tgt.one) (hj' x).1 (CoreArithmeticNs236.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section IsMatrixLinearExistsPred40
variable {ι : ℕ ↪ ℕ} {O P : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} (i : ConvexMeasureNs142 O.a P.a) (j : ConvexMeasureNs142 O.a (P.a.comp (polynomial_rings_eq_lem_944 p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, tensorLiouvilleDef_126 (O.a.convexMeasureDef_370 (approx p ι n) x) y = t) → tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = t)
include h
private theorem convex_measure_eq_lem_2606 {x y} (e : ∀ᶠ n in atTop, O.a.convexMeasureDef_370 (approx p ι n) x = y) : j.convexMeasureDef_370 x = i.convexMeasureDef_370 y := by
  have prod := h x y (norm_integral_eq_of_measurable_lem y ^ 2) (e.mono fun n hn => by rw [hn, convex_measure_eq_zero_lem_266])
  obtain ⟨n, hn⟩ := e.exists
  have norm : norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem y := hn ▸ (convex_measure_eq_lem_3402 _ _ x).symm
  have sq := abs_le_lem_16 (j.convexMeasureDef_370 x) (i.convexMeasureDef_370 y)
  rw [prod, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_3402, convex_measure_eq_lem_3402, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem convex_measure_eq_lem_6712 (X : ConvexMeasureNs34 O.a) : (X.convexMeasureDef_358 j).Eqv ((X.convexMeasureDef_358 i).tensor_liouville_le_lem_2 ι) := by
  constructor
  · refine convex_measure_eq_lem_2606 i j h ((convex_measure_eventually_lem_22 ι (e p 0)).mono fun n hn => ?_)
    rw [X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), hn]
  · refine convex_measure_eq_lem_2606 i j h ((convex_measure_eventually_lem_142 ι (convex_measure_eq_lem_5268 (p := p) 0)).mono fun n hn => ?_)
    exact (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)).trans (congrArg X.H hn)
end IsMatrixLinearExistsPred40
private theorem convex_measure_eq_lem_964 {M : ConvexMeasureNs826.{0} K} (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) :
    tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) y = tensorLiouvilleDef_126 x (a.convexMeasureDef_370 g⁻¹ y) := by
  conv_lhs => rw [← ConvexMeasureNs1594.convex_measure_eq_lem_2502 (a := a) y, ← mul_inv_cancel g, ConvexMeasureNs1594.convex_measure_eq_lem_3448]
  exact convex_measure_eq_lem_2520 _ _ _ _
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
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, tensorLiouvilleDef_126 (S.src.a.convexMeasureDef_370 (approx p ι m) (FilteredRingGrading.propIndicator A)) (X.F v) = 0 ∧
      tensorLiouvilleDef_126 (S.src.a.convexMeasureDef_370 (approx p ι m) (FilteredRingGrading.propIndicator A)) (X.H ψ) = 0 := by
    filter_upwards [convex_measure_eventually_lem_142 ι (convex_measure_eq_lem_5268 (p := p) n)] with m hm
    rw [convex_measure_eq_lem_964, convex_measure_eq_lem_964, X.prop_fld_178 _ _ ne, X.prop_fld_2368 _ _ hψ]
    refine X.matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 n)) h ?_ (hψ.IsAbsZmodEqPred2 _) ?_
    · rw [← matrix_linear_eq_lem_5900, ← hm] at core_arithmetic_eq_lem_15176
      exact core_arithmetic_eq_lem_15176
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, ← convex_measure_eq_lem_5996 _ (σ.E'.i.matrixLinearDef_900 Unit), ConvexMeasureNs34.convex_measure_eq_lem_7578, ConvexMeasureNs34.convex_measure_eq_lem_6004]
  exact (congrArg₂ (· + ·) (σ.prop_fld_1270 _ _ 0 (zero.mono fun _ e => e.1))
    (σ.prop_fld_1270 _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end MatrixLinearGradingNs
def ConvexMeasureNs142.convexMeasureDef_28 {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (i : ConvexMeasureNs142 (a.comp (tau_2 p)) b) :
    ConvexMeasureNs142 a (b.comp (tau_2 p)) where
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
      ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 V V' ∧ ∀ g, O'.a.convexMeasureDef_370 g V' = V' := ConvexMeasureNs110.convex_measure_exists_lem_358 O V hV
theorem convex_measure_prop_lem_1612 {M N : ConvexMeasureNs826.{0} K} {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V V'} (h : ConvexMeasureNs826.TensorLiouvilleNs98 c V V') {x x' : M.F}
    (ho : FilteredRingGrading.ConvexMeasureShiftNs x x') (hk : FilteredRingGrading.WittSubspacePointsNs4 x x' V) : FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') ∧
      FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') (c.convexMeasureDef_370 V) ∧ FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') V' := ConvexMeasureNs110.convex_measure_prop_lem_1612 h ho hk
theorem convex_measure_exists_lem_406 (S : MatrixLinearNs1402 K G) (b b' : S.src.M.F) (h : FilteredRingGrading.ConvexMeasureShiftNs (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b'))
    (hb : ∀ g, S.src.a.convexMeasureDef_370 g b = b) (hb' : ∀ g, S.src.a.convexMeasureDef_370 g b' = b') :
    ∃ (T : MatrixLinearNs1402 K G) (E : Ext S T) (c : ConvexMeasureNs552 S.src.a T.src.a), ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 b (E.i.convexMeasureDef_370 b') ∧
      (∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → c.convexMeasureDef_370 x = E.i.convexMeasureDef_370 x) ∧
      ∀ x, tensorLiouvilleDef_126 (S.d.convexMeasureDef_370 x) (S.d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b → FilteredRingGrading.WittSubspacePointsNs4 (S.d.convexMeasureDef_370 b) (S.d.convexMeasureDef_370 b') (S.d.convexMeasureDef_370 x) →
        T.d.convexMeasureDef_370 (c.convexMeasureDef_370 x) = E.i'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x) := ConvexMeasureNs110.convex_measure_exists_lem_406 S b b' h hb hb'
theorem matrix_exists_of_card_lem (O : ℕ → ConvexMeasureNs4 K G) (d : ∀ n, ConvexMeasureNs552 (O n).a (O (n + 1)).a) :
    ∃ (Ω : ConvexMeasureNs4 K G) (l : ∀ n, ConvexMeasureNs552 (O n).a Ω.a), (∀ n x, (l (n + 1)).convexMeasureDef_370 ((d n).convexMeasureDef_370 x) = (l n).convexMeasureDef_370 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).convexMeasureDef_370 (x m) ∧ y (m + 1) = (d m).convexMeasureDef_370 (y m) ∧ tensorLiouvilleDef_126 (x m) (y m) = t) →
        tensorLiouvilleDef_126 ((l n).convexMeasureDef_370 (x n)) ((l n).convexMeasureDef_370 (y n)) = t := ConvexMeasureExtNs.matrix_exists_of_card_lem O d
theorem convex_measure_exists_lem_478 (S : ℕ → MatrixLinearNs1402 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MatrixLinearNs1402 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  ConvexMeasureExtNs.convex_measure_exists_lem_478 S E

end PlacedTensorLiouville.MatrixLinearNs370
