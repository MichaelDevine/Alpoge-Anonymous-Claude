module

public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearNs20
import Proofs.MatrixLinear.MatrixLinearNs1650Low

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

section WittSubspaceNs1054

private def val_iff_lem_8 (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def polynomial_rings_eq_lem_4506 (p m : ℕ) (s : Finset ℕ) : CoreArithmeticNs3798 p m := ⨆ l ∈ s, mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem 1 l) (m + 3 - l)

private def primeDef_66 (p m : ℕ) : CoreArithmeticNs3798 p m := polynomial_rings_eq_lem_4506 p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem submodule_prime_supp_mem_lem_2 (s : Finset ℕ) : (polynomial_rings_eq_lem_4506 p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem supp_zmod_mem_lem_2 {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem submodule_prime_supp_le_lem (s : Finset ℕ) : polynomial_rings_eq_lem_4506 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (supp_zmod_mem_lem_2 (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem prime_supp_le_lem {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : polynomial_rings_eq_lem_4506 p m s ≤ hyp 1 a := fun _ core_arithmetic_eq_lem_15176 =>
  zmod_iff_lem_72.2 ((Finsupp.mem_supported' _ _).1 (submodule_prime_supp_le_lem s core_arithmetic_eq_lem_15176) a h)

omit [Fact p.Prime] in
private theorem prime_le_lem_56 : primeDef_66 p m ≤ hyp 1 0 := prime_supp_le_lem (by simp)

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_11264 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    polynomial_rings_eq_lem_4506 p m s = mvpolyPolyDef_42 (convexMeasureDef_40 a) (m + 3 - a) ⊔ polynomial_rings_eq_lem_4506 p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem sum_eq_of_zmod_lem_24 {i : ℕ} (hi : i ≤ m + 1) (a : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 a (m + 3 - (i + 2)) = coreArithmeticDef_62 (p ^ i • a) := by
  rw [mvpolyPolyDef_42, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem prime_supp_le_lem_2 (i a b : ℕ) : (absDef_232 i a b 0 : CoreArithmeticNs3798 p m) = coreArithmeticDef_62 (p ^ i • convexMeasureDef_40 a) ⊔ coreArithmeticDef_62 (p ^ (i + 1) • convexMeasureDef_40 b) := by
  rw [absDef_232, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem submodule_prime_supp_le_lem_2 (i a b : ℕ) : (absDef_232 i a b 0 : CoreArithmeticNs3798 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [prime_supp_le_lem_2, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (supp_zmod_mem_lem_2 (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (supp_zmod_mem_lem_2 (by simp) _))

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_1774 {i : ℕ} (hi : i ≤ m) : primeDef_66 p m = absDef_232 i (val_iff_lem_8 m i) (val_iff_lem_8 m (i + 1)) 0 ⊔
    polynomial_rings_eq_lem_4506 p m (((Finset.Ico 2 (m + 3)).erase (val_iff_lem_8 m i)).erase (val_iff_lem_8 m (i + 1))) := by
  rw [primeDef_66, matrix_linear_eq_lem_11264 (a := i + 2) (by simp; omega), sum_eq_of_zmod_lem_24 (by omega), prime_supp_le_lem_2, val_iff_lem_8, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [val_iff_lem_8, ite_eq_left (by omega), matrix_linear_eq_lem_11264 (a := i + 1 + 2) (by simp; omega), sum_eq_of_zmod_lem_24 (by omega)]
  · rw [val_iff_lem_8, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, coreArithmeticDef_62, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem submodule_disjoint_eq_lem {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v 0 = 1) {N : CoreArithmeticNs3798 p m} (hN : N ≤ hyp 1 0) : Disjoint (coreArithmeticDef_62 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [core_arithmetic_eq_lem_15176] using zmod_iff_lem_72.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem submodule_zmod_lt_lem {v w : IsSubmoduleIffPred42 p m} {N : CoreArithmeticNs3798 p m} (hw : w ∈ N) : coreArithmeticDef_62 (v + w) ⊔ N = coreArithmeticDef_62 v ⊔ N := by
  have key : ∀ {v w : IsSubmoduleIffPred42 p m}, w ∈ N → coreArithmeticDef_62 (v + w) ⊔ N ≤ coreArithmeticDef_62 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem matrix_linear_eq_zero_lem_1362 {a b : ℕ} (h : a ≠ b) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (t : ι → AlgClosureLoc6 p) :
    matrix_linear_le_lem_2338 χ (convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) t a = 0 := by
  simp [matrix_linear_le_lem_2338, Finsupp.single_eq_of_ne h]

end WittSubspaceNs1054

namespace MatrixLinearNs850
def SchemesCurvesNs450 (N : CoreArithmeticNs3798 p m) (x : MatrixLinearNs20 p m ι) : Prop :=
  CoreArithmeticNs1194 p (fun D i => X.polynomialRingsDef_452 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) ⊞₂ X.ζ N
variable {X} {N : CoreArithmeticNs3798 p m} {x y : MatrixLinearNs20 p m ι}
theorem SchemesCurvesNs450.mvpoly_poly_eq_lem_20 : X.SchemesCurvesNs450 N (0 : MatrixLinearNs20 p m ι) := CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [convex_measure_eq_lem_2916]

private theorem SchemesCurvesNs450.shift (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) (hx : X.SchemesCurvesNs450 N x) (y : MatrixLinearNs20 p m ι) :
    CoreArithmeticNs1194 p (fun D i => X.polynomialRingsDef_452 (y + x) D i ⊞₂ X.ζ N) fun D i => X.polynomialRingsDef_452 y D i ⊞₂ X.ζ N := by
  have e : ∀ z : MatrixLinearNs20 p m ι, CoreArithmeticNs1194 p (fun D i => X.convexMeasureDef_464 y D i • (X.polynomialRingsDef_452 z D i ⊞₂ X.ζ N))
      fun D i => X.polynomialRingsDef_452 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, X.convex_measure_eq_lem_7442 y D i h hN]).trans ((X.convex_measure_le_lem_1366 y z).box (.core_arithmetic_eq_lem_114 _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((CoreArithmeticNs1194.smul _ (CoreArithmeticNs1194.trans hx SchemesCurvesNs450.mvpoly_poly_eq_lem_20.symm)).trans e₀)

theorem SchemesCurvesNs450.add (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) (hx : X.SchemesCurvesNs450 N x) (hy : X.SchemesCurvesNs450 N y) : X.SchemesCurvesNs450 N (x + y) :=
  (hy.shift h hN x).trans hx

theorem SchemesCurvesNs450.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) (hx : X.SchemesCurvesNs450 N x) : X.SchemesCurvesNs450 N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans SchemesCurvesNs450.mvpoly_poly_eq_lem_20

variable (X)

private theorem matrix_linear_eq_lem_1218 : X.SchemesCurvesNs450 (primeDef_66 p m) (matrix_linear_le_lem_2338 (1 : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (convexMeasureDef_40 (val_iff_lem_8 m 0))) := by
  have one : matrix_linear_le_lem_2338 (1 : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (convexMeasureDef_40 (val_iff_lem_8 m 0) : IsSubmoduleIffPred42 p m) = Finsupp.single 1 (convexMeasureDef_40 2) := by
    simpa [matrix_linear_le_of_matrix_lem_2, val_iff_lem_8, MonoidAlgebra.one_def] using convex_measure_eq_lem_4696 (p := p) (m := m) (ι := ι) 1 1 (convexMeasureDef_40 2)
  have mem : (convexMeasureDef_40 2 : IsSubmoduleIffPred42 p m) ∈ primeDef_66 p m := by
    rw [primeDef_66, matrix_linear_eq_lem_11264 (a := 0 + 2) (by simp), sum_eq_of_zmod_lem_24 (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : IsSubmoduleIffPred42 p m, v 0 = 1 → X.ζ (coreArithmeticDef_62 v) ⊞₂ X.ζ (primeDef_66 p m) = X.ζ (coreArithmeticDef_62 v ⊔ primeDef_66 p m) := fun _ core_arithmetic_eq_lem_15176 =>
    (X.witt_subspace_eq_lem_1744 (.inl (Submodule.fg_span_singleton _)) (.inl (submodule_prime_supp_mem_lem_2 _)) (submodule_disjoint_eq_lem core_arithmetic_eq_lem_15176 prime_le_lem_56)).symm
  rw [SchemesCurvesNs450, one]
  refine ((X.convex_measure_eq_lem_6464 _).box (.core_arithmetic_eq_lem_114 _)).trans (.core_arithmetic_eq_lem_216 fun _ _ => ?_)
  change X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), submodule_zmod_lt_lem mem]

section Step
variable {a b : ℕ} (s t : ι → AlgClosureLoc6 p)

variable (a b) in
private def IsAbsPropPred42 (D : ℕ) (x : ι) : ConvexMeasureLatticeNs (Ω.Sub Unit) :=
  (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹ * X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x + t x) * (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x))⁻¹

private theorem matrix_linear_eq_lem_5290 (D : ℕ) (x : ι) (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 a) : X.IsAbsPropPred42 a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.convex_measure_eq_lem_4584 _ _ _ _ h hN).symm
  rw [IsAbsPropPred42, mul_smul, mul_smul, inv, X.convex_measure_eq_lem_4584 _ _ _ _ h hN, inv]

private theorem matrix_linear_eq_lem_606 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D x => X.IsAbsPropPred42 a b s t D x • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D x)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + -matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b))) := by
  have off : ∀ (χ' : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) {y : MatrixLinearNs20 p m ι}, (∀ r, y r a = 0) → ∀ r, (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 b) + y : MatrixLinearNs20 p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, matrix_linear_eq_zero_lem_1362 hab, hy, add_zero]
  have h₀ : ∀ r, (0 : MatrixLinearNs20 p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.convex_measure_eq_lem_5814 ha χ h₀ hb hab s
  have h₂ := X.convex_measure_eq_lem_2244 ha χ (off (-(matrix_linear_le_of_matrix_lem_2 s * χ)) h₀) hb hab (s + t)
  have h₃ := X.convex_measure_eq_lem_5814 ha χ (off (matrix_linear_le_of_matrix_lem_2 (s + t) * χ) (off (-(matrix_linear_le_of_matrix_lem_2 s * χ)) h₀)) hb hab t
  have e : matrix_linear_le_lem_2338 (-(matrix_linear_le_of_matrix_lem_2 t * χ)) (convexMeasureDef_40 b) + (matrix_linear_le_lem_2338 (matrix_linear_le_of_matrix_lem_2 (s + t) * χ) (convexMeasureDef_40 b) + (matrix_linear_le_lem_2338 (-(matrix_linear_le_of_matrix_lem_2 s * χ)) (convexMeasureDef_40 b) + 0)) =
      -matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) := by
    rw [add_zero, ← convex_measure_eq_lem_1662, ← convex_measure_eq_lem_1662, ← convex_measure_eq_zero_lem_688, matrixLinearDef_28]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a))] at h₁
  exact (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => by rw [IsAbsPropPred42, mul_smul, mul_smul]; rfl).trans
    ((CoreArithmeticNs1194.smul _ ((CoreArithmeticNs1194.smul _ h₁).trans h₂)).trans h₃)

private theorem matrix_linear_prop_lem_972 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0)
    (rel : CoreArithmeticNs1194 p (fun D x => X.IsAbsPropPred42 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)}
    (hχ : X.SchemesCurvesNs450 N (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a))) : X.SchemesCurvesNs450 N (matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b)) := by
  have IsConvexMeasureExistsPred82 : coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne ha))
  have IsSumEqZeroPred6 : X.SchemesCurvesNs450 N (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + -matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b)) := by
    refine ((X.matrix_linear_eq_lem_606 s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => (ConvexMeasureLatticeNs.convex_measure_eq_lem_5054 _ _ _).symm).trans ((CoreArithmeticNs1194.smul _ hχ).trans ?_)
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans ((CoreArithmeticNs1194.core_arithmetic_eq_lem_114 _).box rel)
    rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, X.matrix_linear_eq_lem_5290 s t D x (.inl (Submodule.fg_span_singleton _)) IsConvexMeasureExistsPred82]
  simpa using hχ.add h hN (IsSumEqZeroPred6.mvpoly_poly_eq_lem_14 h hN)

private theorem matrix_linear_eq_lem_7588 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    CoreArithmeticNs1194 p (fun D x => X.IsAbsPropPred42 (val_iff_lem_8 m i) (val_iff_lem_8 m (i + 1)) s t D x • X.ζ (primeDef_66 p m)) fun _ _ => X.ζ (primeDef_66 p m) := by
  have ne : val_iff_lem_8 m i ≠ val_iff_lem_8 m (i + 1) := by unfold val_iff_lem_8; split_ifs <;> omega
  have fg : (absDef_232 i (val_iff_lem_8 m i) (val_iff_lem_8 m (i + 1)) 0 : CoreArithmeticNs3798 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [matrix_linear_eq_lem_1774 hi, X.witt_subspace_eq_lem_1744 (.inl fg) (.inl (submodule_prime_supp_mem_lem_2 _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (submodule_prime_supp_le_lem_2 _ _ _) (submodule_prime_supp_le_lem _))]
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans ((X.convex_measure_eq_lem_1480 hi ne s t hst).box (.core_arithmetic_eq_lem_114 _))
  rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, X.matrix_linear_eq_lem_5290 s t D x (.inl (submodule_prime_supp_mem_lem_2 _)) (prime_supp_le_lem (by simp)), IsAbsPropPred42]

end Step

private theorem prod_mem_lem_178 (s t : ℕ → ι → AlgClosureLoc6 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.SchemesCurvesNs450 (primeDef_66 p m) (matrix_linear_le_lem_2338 (∏ j ∈ Finset.range i, matrixLinearDef_28 (s j) (t j)) (convexMeasureDef_40 (val_iff_lem_8 m i))) := by
  induction i with
  | zero => exact X.matrix_linear_eq_lem_1218
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.matrix_linear_prop_lem_972 _ _ ?_ ?_ ?_ (.inl (submodule_prime_supp_mem_lem_2 _)) prime_le_lem_56 (X.matrix_linear_eq_lem_7588 _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold val_iff_lem_8; split_ifs <;> omega

private theorem matrix_linear_ne_zero_lem_284 {χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)} (h : X.SchemesCurvesNs450 (primeDef_66 p m) (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1))) : X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : MatrixLinearNs806 p m) l, MatrixLinearNs2552 1 l (coreArithmeticDef_62 (convexMeasureDef_40 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, zmod_iff_lem_72.1 hu]))⟩
  refine CoreArithmeticNs1194.box ?_ (.core_arithmetic_eq_lem_114 _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => matrix_linear_prop_of_abs_lem 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.convex_measure_prop_lem_678 (line l (by omega)) (.inr ⟨submodule_eq_lem_464 1 0, zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => zmod_iff_lem_72.2 (matrix_linear_eq_zero_lem_1362 (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem prod_prop_lem_4 (s t : Fin (m + 1) → ι → AlgClosureLoc6 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 (∏ j, matrixLinearDef_28 (s j) (t j)) (convexMeasureDef_40 1)) := by
  have e := X.prod_mem_lem_178 (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, val_iff_lem_8, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.matrix_linear_ne_zero_lem_284 e

theorem matrix_linear_prop_lem_920 {χ χ' : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)} (h : χ - χ' ∈ polyIdealPrimeDef (ι → AlgClosureLoc6 p) ^ (m + 1)) :
    CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1))) (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 1))) := by
  have adm : MatrixLinearNs1468 (⊥ : CoreArithmeticNs3798 p m) := .inl Submodule.fg_bot
  have fx : X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 (χ - χ') (convexMeasureDef_40 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 ψ (convexMeasureDef_40 1))) ?_ ?_ ?_ ?_ (abs_prod_exists_lem_4 m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.prod_prop_lem_4 s t hst
    · rw [convex_measure_eq_zero_lem_678]; exact SchemesCurvesNs450.mvpoly_poly_eq_lem_20
    · intro ψ ψ' _ _ hψ hψ'
      rw [convex_measure_eq_lem_1662]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [convex_measure_eq_zero_lem_688]; exact hψ.mvpoly_poly_eq_lem_14 adm bot_le
  have e := fx.shift adm bot_le (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 1))
  rw [← convex_measure_eq_lem_1662, add_sub_cancel, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot] at e
  simpa only [convex_measure_eq_lem_2852] using e
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
