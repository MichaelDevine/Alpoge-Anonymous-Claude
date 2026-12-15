module

public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearNs20Part2
import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2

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
private theorem submodule_prime_supp_le_lem (s : Finset ℕ) :
    polynomial_rings_eq_lem_4506 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem prime_supp_le_lem {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : polynomial_rings_eq_lem_4506 p m s ≤ hyp 1 a :=
  (submodule_prime_supp_le_lem s).trans fun _ core_arithmetic_eq_lem_15176 => zmod_iff_lem_72.2 ((Finsupp.mem_supported' _ _).1 core_arithmetic_eq_lem_15176 a h)

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_11264 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    polynomial_rings_eq_lem_4506 p m s = mvpolyPolyDef_42 (convexMeasureDef_40 a) (m + 3 - a) ⊔ polynomial_rings_eq_lem_4506 p m (s.erase a) := by
  unfold polynomial_rings_eq_lem_4506
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem sum_eq_of_zmod_lem_24 {i : ℕ} (hi : i ≤ m + 1) (a : IsSubmoduleIffPred42 p m) :
    mvpolyPolyDef_42 a (m + 3 - (i + 2)) = coreArithmeticDef_62 (p ^ i • a) := by
  rw [mvpolyPolyDef_42, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem submodule_prime_supp_le_lem_2 (i a b : ℕ) :
    (absDef_232 i a b 0 : CoreArithmeticNs3798 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [absDef_232, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_1774 {i : ℕ} (hi : i ≤ m) : primeDef_66 p m = absDef_232 i (val_iff_lem_8 m i) (val_iff_lem_8 m (i + 1)) 0 ⊔
    polynomial_rings_eq_lem_4506 p m (((Finset.Ico 2 (m + 3)).erase (val_iff_lem_8 m i)).erase (val_iff_lem_8 m (i + 1))) := by
  have h0 : val_iff_lem_8 m i = i + 2 := by unfold val_iff_lem_8; split <;> omega
  rw [primeDef_66, h0, matrix_linear_eq_lem_11264 (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    sum_eq_of_zmod_lem_24 (i := i) (by omega), absDef_232, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : val_iff_lem_8 m (i + 1) = i + 3 := by unfold val_iff_lem_8; split <;> omega
    rw [h1,
      matrix_linear_eq_lem_11264 (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      sum_eq_of_zmod_lem_24 (i := i + 1) (by omega)]
  · have h1 : val_iff_lem_8 m (i + 1) = 1 := by unfold val_iff_lem_8; split <;> omega
    have e1 : (p ^ (i + 1) • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show coreArithmeticDef_62 (0 : IsSubmoduleIffPred42 p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem submodule_ne_lem {v : IsSubmoduleIffPred42 p m} {c : ℕ} (h : v c = 0) : coreArithmeticDef_62 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 h)

omit [Fact p.Prime] in
private theorem submodule_disjoint_eq_lem {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v 0 = 1) {N : CoreArithmeticNs3798 p m} (hN : N ≤ hyp 1 0) :
    Disjoint (coreArithmeticDef_62 v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [core_arithmetic_eq_lem_15176] using zmod_iff_lem_72.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem submodule_zmod_lt_lem {v w : IsSubmoduleIffPred42 p m} {N : CoreArithmeticNs3798 p m} (hw : w ∈ N) :
    coreArithmeticDef_62 (v + w) ⊔ N = coreArithmeticDef_62 v ⊔ N := by
  have key : ∀ {v w : IsSubmoduleIffPred42 p m}, w ∈ N → coreArithmeticDef_62 (v + w) ⊔ N ≤ coreArithmeticDef_62 v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end WittSubspaceNs1054

namespace MatrixLinearNs850
def SchemesCurvesNs450 (N : CoreArithmeticNs3798 p m) (x : MatrixLinearNs20 p m ι) : Prop :=
  CoreArithmeticNs1194 p (fun D i => X.polynomialRingsDef_452 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) ⊞₂ X.ζ N
variable {X} {N : CoreArithmeticNs3798 p m} {x y : MatrixLinearNs20 p m ι}
theorem SchemesCurvesNs450.mvpoly_poly_eq_lem_20 : X.SchemesCurvesNs450 N (0 : MatrixLinearNs20 p m ι) :=
  CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [X.convex_measure_eq_lem_2916]

private theorem SchemesCurvesNs450.shift (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) (hx : X.SchemesCurvesNs450 N x) (y : MatrixLinearNs20 p m ι) :
    CoreArithmeticNs1194 p (fun D i => X.polynomialRingsDef_452 (y + x) D i ⊞₂ X.ζ N) fun D i => X.polynomialRingsDef_452 y D i ⊞₂ X.ζ N := by
  have L : ∀ z, CoreArithmeticNs1194 p (fun D i => X.convexMeasureDef_464 y D i • (X.polynomialRingsDef_452 z D i ⊞₂ X.ζ N))
      fun D i => X.polynomialRingsDef_452 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, X.convex_measure_eq_lem_7442 y D i h hN]).trans
      ((X.convex_measure_le_lem_1366 y z).box (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 fun _ _ => X.ζ N))
  unfold SchemesCurvesNs450 at hx
  refine (L x).symm.trans ((hx.smul (X.convexMeasureDef_464 y)).trans ?_)
  simpa only [add_zero, X.convex_measure_eq_lem_2916] using L 0

theorem SchemesCurvesNs450.add (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) (hx : X.SchemesCurvesNs450 N x) (hy : X.SchemesCurvesNs450 N y) :
    X.SchemesCurvesNs450 N (x + y) :=
  (SchemesCurvesNs450.shift h hN hy x).trans hx

theorem SchemesCurvesNs450.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) (hx : X.SchemesCurvesNs450 N x) : X.SchemesCurvesNs450 N (-x) := by
  have S := SchemesCurvesNs450.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [X.convex_measure_eq_lem_2916])

variable (X)

private theorem matrix_linear_eq_lem_1218 : X.SchemesCurvesNs450 (primeDef_66 p m) (matrix_linear_le_lem_2338 (1 : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (convexMeasureDef_40 (val_iff_lem_8 m 0))) := by
  have h0 : val_iff_lem_8 m 0 = 2 := by unfold val_iff_lem_8; split <;> omega
  have e : matrix_linear_le_lem_2338 (1 : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (convexMeasureDef_40 (val_iff_lem_8 m 0) : IsSubmoduleIffPred42 p m) = Finsupp.single 1 (convexMeasureDef_40 2) := by
    simpa [h0, witt_subspace_eq_lem_2848] using convex_measure_eq_lem_4696 (p := p) (m := m) (1 : ℤ) (1 : ι → AlgClosureLoc6 p) (convexMeasureDef_40 2)
  have mem : (convexMeasureDef_40 2 : IsSubmoduleIffPred42 p m) ∈ primeDef_66 p m := by
    rw [primeDef_66, matrix_linear_eq_lem_11264 (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), sum_eq_of_zmod_lem_24 (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : IsSubmoduleIffPred42 p m) (core_arithmetic_eq_lem_15176 : v 0 = 1) : X.ζ (coreArithmeticDef_62 v ⊔ primeDef_66 p m) = X.ζ (coreArithmeticDef_62 v) ⊞₂ X.ζ (primeDef_66 p m) :=
    X.witt_subspace_eq_lem_1744 (.inl (Submodule.fg_span_singleton _)) (.inl (submodule_prime_supp_mem_lem_2 _))
      (submodule_disjoint_eq_lem core_arithmetic_eq_lem_15176 (prime_supp_le_lem (by simp)))
  unfold SchemesCurvesNs450
  rw [e]
  refine ((X.convex_measure_eq_lem_6464 (convexMeasureDef_40 2)).box (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 fun _ _ => X.ζ (primeDef_66 p m))).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_)
  show X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 2 : IsSubmoduleIffPred42 p m).erase 0)) ⊞₂ X.ζ (primeDef_66 p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), submodule_zmod_lt_lem mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → AlgClosureLoc6 p)

variable (a b) in
private def IsAbsPropPred42 (D : ℕ) (x : ι) : ConvexMeasureLatticeNs (Ω.Sub Unit) :=
  (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹ * X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x + t x) * (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x))⁻¹

private theorem matrix_linear_eq_lem_5290 (D : ℕ) (x : ι) (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 a) :
    X.IsAbsPropPred42 a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.convex_measure_eq_lem_4584 a (convexMeasureDef_40 b) D r h hN
  rw [IsAbsPropPred42, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem matrix_linear_eq_lem_606 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D x => X.IsAbsPropPred42 a b s t D x • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a)) D x)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + -matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b))) := by
  have h0 : ∀ u, (0 : MatrixLinearNs20 p m ι) u a = 0 := fun _ => rfl
  have h1 := convex_measure_eq_zero_lem_186 hab (-(matrix_linear_le_of_matrix_lem_2 s * χ)) h0
  have h2 := convex_measure_eq_zero_lem_186 hab (matrix_linear_le_of_matrix_lem_2 (s + t) * χ) h1
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans
    ((((X.convex_measure_eq_lem_5814 ha χ h0 hb hab s).smul fun D x => X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x + t x)).smul
      fun D x => (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹).trans
    (((X.convex_measure_eq_lem_2244 ha χ h1 hb hab (s + t)).smul fun D x => (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹).trans
      ((X.convex_measure_eq_lem_5814 ha χ h2 hb hab t).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => congrArg (X.polynomialRingsDef_452 · D x)
        (by rw [add_zero, ← convex_measure_eq_lem_1662, ← convex_measure_eq_lem_1662, ← convex_measure_eq_zero_lem_688, matrixLinearDef_28]; congr 2; ring)))))
  rw [IsAbsPropPred42, mul_smul, mul_smul, add_zero]

private theorem matrix_linear_prop_lem_972 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : MatrixLinearNs1468 N)
    (hN : N ≤ hyp 1 0)
    (rel : CoreArithmeticNs1194 p (fun D x => X.IsAbsPropPred42 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)}
    (hχ : X.SchemesCurvesNs450 N (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a))) : X.SchemesCurvesNs450 N (matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b)) := by
  have H : X.SchemesCurvesNs450 N (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 a) + -matrix_linear_le_lem_2338 (χ * matrixLinearDef_28 s t) (convexMeasureDef_40 b)) := by
    have hz : (coreArithmeticDef_62 (convexMeasureDef_40 0) : CoreArithmeticNs3798 p m) ≤ hyp 1 a :=
      submodule_ne_lem (Finsupp.single_eq_of_ne ha)
    unfold SchemesCurvesNs450 at hχ ⊢
    refine ((X.matrix_linear_eq_lem_606 s t ha hb hab χ).box rel).symm.trans ?_
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => (ConvexMeasureLatticeNs.convex_measure_eq_lem_5054 _ _ _).symm).trans
      ((hχ.smul (X.IsAbsPropPred42 a b s t)).trans ?_)
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans ((CoreArithmeticNs1194.core_arithmetic_eq_lem_114 fun _ _ => X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))).box rel)
    rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, X.matrix_linear_eq_lem_5290 s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (SchemesCurvesNs450.mvpoly_poly_eq_lem_14 h hN H).add h hN hχ

private theorem matrix_linear_eq_lem_7588 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    CoreArithmeticNs1194 p (fun D x => X.IsAbsPropPred42 (val_iff_lem_8 m i) (val_iff_lem_8 m (i + 1)) s t D x • X.ζ (primeDef_66 p m))
      fun _ _ => X.ζ (primeDef_66 p m) := by
  have hab : val_iff_lem_8 m i ≠ val_iff_lem_8 m (i + 1) := by unfold val_iff_lem_8; split <;> split <;> omega
  have schemes_curves_eq_lem_420 : MatrixLinearNs1468 (absDef_232 i (val_iff_lem_8 m i) (val_iff_lem_8 m (i + 1)) 0 : CoreArithmeticNs3798 p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [matrix_linear_eq_lem_1774 hi, X.witt_subspace_eq_lem_1744 schemes_curves_eq_lem_420 (.inl (submodule_prime_supp_mem_lem_2 _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (submodule_prime_supp_le_lem_2 _ _ _)
      (submodule_prime_supp_le_lem _))]
  exact (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ConvexMeasureLatticeNs.convex_measure_eq_lem_5054 _ _ _).trans ((X.convex_measure_eq_lem_1480 hi hab s t hst).box
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => X.matrix_linear_eq_lem_5290 s t D x (.inl (submodule_prime_supp_mem_lem_2 _)) (prime_supp_le_lem (by simp))))

end Step

private theorem prod_mem_lem_178 (s t : ℕ → ι → AlgClosureLoc6 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.SchemesCurvesNs450 (primeDef_66 p m) (matrix_linear_le_lem_2338 (∏ j ∈ Finset.range i, matrixLinearDef_28 (s j) (t j)) (convexMeasureDef_40 (val_iff_lem_8 m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.matrix_linear_eq_lem_1218
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.matrix_linear_prop_lem_972 (s i) (t i) (by unfold val_iff_lem_8; split <;> omega) (by unfold val_iff_lem_8; split <;> omega)
      (by unfold val_iff_lem_8; split <;> split <;> omega) (.inl (submodule_prime_supp_mem_lem_2 _)) (prime_supp_le_lem (by simp))
      (X.matrix_linear_eq_lem_7588 (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem matrix_linear_ne_zero_lem_284 {χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)} (h : X.SchemesCurvesNs450 (primeDef_66 p m) (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1))) :
    X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1)) := by
  obtain ⟨c, hc⟩ := h
  refine CoreArithmeticNs1194.box ⟨c, hc.mono fun D hD i => X.matrix_linear_prop_of_abs_lem 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 _)
  all_goals
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have h_ne_zero_hyp_608 : l ≠ 0 := by omega
  · refine X.convex_measure_prop_lem_678 (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      submodule_ne_lem ?_⟩)
      (.inr ⟨submodule_eq_lem_464 1 0, zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne h_ne_zero_hyp_608.symm)⟩)
      (fun t => by
        rw [prime_coeff_eq_lem]
        exact zsmul_mem (zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne h_ne_zero_hyp_608, Finsupp.single_eq_of_ne h_ne_zero_hyp_608] using zmod_iff_lem_72.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      submodule_ne_lem (Finsupp.single_eq_of_ne h_ne_zero_hyp_608)⟩)

theorem prod_prop_lem_4 (s t : Fin (m + 1) → ι → AlgClosureLoc6 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 (∏ j, matrixLinearDef_28 (s j) (t j)) (convexMeasureDef_40 1)) := by
  have e :=
    X.prod_mem_lem_178 (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show val_iff_lem_8 m (m + 1) = 1 by unfold val_iff_lem_8; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.matrix_linear_ne_zero_lem_284 e

theorem matrix_linear_prop_lem_920 {χ χ' : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)} (h : χ - χ' ∈ polyIdealPrimeDef (ι → AlgClosureLoc6 p) ^ (m + 1)) :
    CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1))) (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 1))) := by
  have A : MatrixLinearNs1468 (⊥ : CoreArithmeticNs3798 p m) := .inl Submodule.fg_bot
  have B : (⊥ : CoreArithmeticNs3798 p m) ≤ hyp 1 0 := bot_le
  have F : X.SchemesCurvesNs450 ⊥ (matrix_linear_le_lem_2338 (χ - χ') (convexMeasureDef_40 1)) := by
    have hc := abs_prod_exists_lem_4 m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.prod_prop_lem_4 s t hst
    | zero => rw [convex_measure_eq_zero_lem_678]; exact SchemesCurvesNs450.mvpoly_poly_eq_lem_20
    | add x y _ _ hx hy => rw [convex_measure_eq_lem_1662]; exact hx.add A B hy
    | neg x _ hx => rw [convex_measure_eq_zero_lem_688]; exact hx.mvpoly_poly_eq_lem_14 A B
  have S := SchemesCurvesNs450.shift A B F (matrix_linear_le_lem_2338 χ' (convexMeasureDef_40 1))
  rw [← convex_measure_eq_lem_1662, add_sub_cancel] at S
  simpa only [X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, convex_measure_eq_lem_2852] using S
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
