import Proofs.PolynomialRings.PolynomialRingsNs1370ArtinGaloisNs2300
import Proofs.PolynomialRings.PolynomialRingsNsNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
theorem card_ncard_abs_eventually_lem {X : Type} {a : Germ convexMeasureDef_686 X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n = f n := h ▸ polynomial_rings_iff_lem_82 f
theorem ncard_abs_eventually_of_card_lem {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in convexMeasureDef_686, (T n).card = e) :
    {x : Germ convexMeasureDef_686 X | ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ convexMeasureDef_686 X | ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ convexMeasureDef_686 X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((polynomial_rings_eventually_lem_26 x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => card_ncard_abs_eventually_lem a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem artin_galois_eq_lem_86 {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in convexMeasureDef_686, ∃ c : ArtinGaloisStruct462, suppCoeffDef n x = c • suppCoeffDef n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => polynomial_rings_eventually_lem_20 c (y i)).mono fun n h => ⟨IsMvpolyPolyCoeffEventuallyPred c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ convexMeasureDef_686 ArtinGaloisStruct462), funext fun i => polynomial_rings_iff_lem_360.2 ?_⟩
  filter_upwards [h, polynomial_rings_eventually_lem_20 (c : Germ convexMeasureDef_686 ArtinGaloisStruct462) (y i), polynomial_rings_iff_lem_82 c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem artin_galois_ne_zero_lem_302 {κ : Type} [Field κ] {A B : MatrixLinearNs2040 κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : matrix_linear_exists_lem A B ∈ MatrixLinearNs1918 κ := by
  have x0 : algebraMap (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : MatrixLinearNs2040 κ 2, A.IsHomogeneous d → ∃ y ∈ MatrixLinearNs1918 κ, algebraMap _ (MatrixLinearNs718 κ) A = algebraMap (MatrixLinearNs2040 κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => matrix_linear_exists_lem (X i) (X 0)) A, Algebra.adjoin_le (S := (MatrixLinearNs1918 κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (MatrixLinearNs718 κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (PolynomialRingsNs.matrix_linear_eq_lem_5798 h _ _))⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := k A a
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := k B b
  rw [matrix_linear_exists_lem, y2, matrix_linear_ne_zero_lem_38, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776
theorem matrixLinearDef_20 {κ W : Type} [Field κ] [Field W] (Θ : MatrixLinearNs2040 κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : MatrixLinearNs718 κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (matrix_linear_exists_lem A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : MatrixLinearNs2040 κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp PolynomialRingsNs.mvpolyPolyDef_874.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [PolynomialRingsNs.mvpoly_poly_coeff_eq_lem_96 a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [PolynomialRingsNs.poly_coeff_ne_zero_of_mvpoly_lem_2] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [matrix_linear_exists_lem, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem artin_galois_eq_lem_1708 {κ : Type} [Field κ] (c : κ) : algebraMap κ (MatrixLinearNs718 κ) c = matrix_linear_exists_lem (C c) 1 := by rw [matrix_linear_exists_lem, map_one, div_one]; rfl

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
