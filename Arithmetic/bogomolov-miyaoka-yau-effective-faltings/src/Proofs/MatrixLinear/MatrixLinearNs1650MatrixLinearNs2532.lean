module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

section ConvexMeasureCellNs6
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def MatrixLinearNs2532 (N : ConvexMeasureCellNs8 M) (e : ConvexMeasureLatticeNs (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.matrixLinearDef_58 (N.polynomial_rings_eq_lem_74 f)) = (e.1 S).matrixLinearDef_58 (N.polynomial_rings_eq_lem_74 f)

namespace MatrixLinearNs2532
variable {N : ConvexMeasureCellNs8 M} {e e' : ConvexMeasureLatticeNs (M.Sub Unit)}
theorem mvpoly_poly_eq_lem : MatrixLinearNs2532 N 1 := fun _ _ => rfl
theorem mul (h : MatrixLinearNs2532 N e) (h' : MatrixLinearNs2532 N e') : MatrixLinearNs2532 N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).matrixLinearDef_58 _
  rw [h', h]
theorem sum_prod_mem_of_mvpoly_poly_lem {l : List (ConvexMeasureLatticeNs (M.Sub Unit))} (h : ∀ e ∈ l, MatrixLinearNs2532 N e) : MatrixLinearNs2532 N l.prod :=
  List.prod_induction _ (fun _ _ => mul) mvpoly_poly_eq_lem h
theorem tensor_liouville_prop_lem_2 {u : (TensorLiouvilleTellNs M)ˣ} (h : N.ConvexMeasureCellNs6 u.1) : MatrixLinearNs2532 N (convexMeasureDef_274 u) := fun f S => by
  change (S.matrixLinearDef_58 _).matrixLinearDef_58 u.1 = (S.matrixLinearDef_58 u.1).matrixLinearDef_58 _
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, (h f).eq]
theorem matrixDef_46 (h : MatrixLinearNs2532 N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 f) x y c) :
    HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 f) (e • x) (e • y) c := fun a => by
  rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_7182, ConvexMeasureLatticeNs.convex_measure_eq_lem_7182, ← h]
  exact e.1.monotone (s a)
theorem matrix_linear_eq_lem_7898 (h : MatrixLinearNs2532 N e) (p D : ℕ) (t : Kˣ) : e * convexMeasureDef_274 (N.tor p D t) = convexMeasureDef_274 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end MatrixLinearNs2532

theorem ConvexMeasureCellNs4.matrix_linear_eq_lem_7018 {N : ConvexMeasureCellNs8 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : ConvexMeasureCellNs4 N p y) {e : ℕ → ι → ConvexMeasureLatticeNs (M.Sub Unit)}
    (he : ∀ D i, MatrixLinearNs2532 N (e D i)) : ConvexMeasureCellNs4 N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).matrixDef_46 (hD i f hf hp)⟩
end ConvexMeasureCellNs6

section CoreArithmeticNs502
variable {p m : ℕ}
theorem matrix_linear_prop_lem_2042 {k : ℕ →₀ ℤ} {a : ℕ} {u : IsSubmoduleIffPred42 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    MatrixLinearNs614 (convexMeasureDef_476 a u) k k := submodule_abs_zmod_eq_lem (supp_iff_lem_14.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem matrix_linear_eq_lem_3938 {a : ℕ} (ha : a ≠ 0) {w : IsSubmoduleIffPred42 p m} (hw : w 0 = 0) (u : IsSubmoduleIffPred42 p m) :
    convexMeasureDef_476 a w * convexMeasureDef_476 0 u = convexMeasureDef_476 0 (u + u a • w.erase a) * convexMeasureDef_476 a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (convexMeasureDef_476 a w).1 ((convexMeasureDef_476 0 u).1 v) = (convexMeasureDef_476 0 _).1 ((convexMeasureDef_476 a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [matrix_linear_eq_lem_12624, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem submodule_eq_zero_lem_52 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (coreArithmeticDef_62 v) := Or.inl (Submodule.fg_span_singleton v)
theorem matrix_linear_eq_lem_5218 (k : ℕ →₀ ℤ) (a : ℕ) : WittSubspaceNs908 k (coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)) :=
  matrix_linear_eq_lem_6092 (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end CoreArithmeticNs502

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
theorem matrix_linear_ne_zero_lem_80 {g : MatrixLinearNs806 p m} {N : ConvexMeasureCellNs8 Ω} (h : X.coreArithmeticDef_2050 g N = N) : MatrixLinearNs2532 N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).matrixLinearDef_58 _
  rw [convex_measure_eq_lem_1286, N.convex_measure_eq_lem_1686 (X.act.convex_measure_eq_lem_6806 g)]
  exact congrArg (fun N' : ConvexMeasureCellNs8 Ω => CoreArithmeticNs170.Sub.matrixLinearDef_58 (N'.polynomial_rings_eq_lem_74 f) _) h
theorem matrix_linear_prop_lem_1144 {k : ℕ →₀ ℤ} {a : ℕ} {u : IsSubmoduleIffPred42 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : AlgClosureLoc6 p) :
    MatrixLinearNs2532 (X.core_arithmetic_le_lem_114 k) (X.artinGaloisDef_1432 a u D t) := by
  unfold artinGaloisDef_1432
  split_ifs with ht
  · exact MatrixLinearNs2532.mvpoly_poly_eq_lem
  · have hc : (X.core_arithmetic_le_lem_114 k).ConvexMeasureCellNs6 ((X.matrixLinearDef_216 a).tor p D (Units.mk0 t ht)).1 := X.matrix_linear_eq_lem_7750 _ _ _
    exact ((MatrixLinearNs2532.tensor_liouville_prop_lem_2 hc.core_arithmetic_eq_lem_90).mul (X.matrix_linear_ne_zero_lem_80 (X.sum_mem_lem_1464 (matrix_linear_prop_lem_2042 h)))).mul (MatrixLinearNs2532.tensor_liouville_prop_lem_2 hc)
theorem matrix_linear_prop_lem_858 {k : ℕ →₀ ℤ} {𝔴 : ConvexMeasureNs874 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    MatrixLinearNs2532 (X.core_arithmetic_le_lem_114 k) (X.convexMeasureDef_320 𝔴 D i) := by
  refine MatrixLinearNs2532.sum_prod_mem_of_mvpoly_poly_lem fun e he => ?_
  simp only [ConvexMeasureNs874.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.matrix_linear_prop_lem_1144 (h x hx) D _
theorem matrix_linear_eq_lem_12674 (k : ℕ →₀ ℤ) (a D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 a)) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 a)) :=
  convex_measure_eq_lem_7458 fun c => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (X.sum_mem_lem_1840 (submodule_eq_zero_lem_52 _) (matrix_linear_eq_lem_5218 k a) c) _

theorem matrix_linear_eq_lem_2954 (x : IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) (𝔴 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 (x :: 𝔴) D i = X.artinGaloisDef_1432 0 x.1 D (x.2 i) * X.convexMeasureDef_320 𝔴 D i := by simp [convexMeasureDef_320, convexMeasureDef_860, ConvexMeasureNs874.at]
theorem matrix_linear_eq_lem_4770 (D : ℕ) (i : ι) : X.convexMeasureDef_320 ([] : ConvexMeasureNs874 p m ι) D i = 1 := rfl
theorem matrix_linear_eq_lem_11054 (𝔴 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) : X.IsPolynomialRingsExistsPred10 𝔴 D i = X.convexMeasureDef_320 𝔴 D i • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := rfl
theorem matrix_linear_eq_lem_3348 (x : IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p)) (𝔴 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) :
    X.IsPolynomialRingsExistsPred10 (x :: 𝔴) D i = X.artinGaloisDef_1432 0 x.1 D (x.2 i) • X.IsPolynomialRingsExistsPred10 𝔴 D i := by rw [matrix_linear_eq_lem_11054, matrix_linear_eq_lem_2954, mul_smul, matrix_linear_eq_lem_11054]
theorem matrix_linear_eq_lem_840 (𝔴 : ConvexMeasureNs874 p m ι) (r : ι → (AlgClosureLoc6 p)ˣ) (D : ℕ) (i : ι) :
    convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (r i))⁻¹ * X.convexMeasureDef_320 𝔴 D i * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (r i)) =
      X.convexMeasureDef_320 (𝔴.map fun x => (x.1, (fun i => (r i : AlgClosureLoc6 p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [matrix_linear_eq_lem_4770]
  | cons x 𝔴 ih =>
    rw [List.map_cons, matrix_linear_eq_lem_2954, matrix_linear_eq_lem_2954, ← ih]
    simp only [Pi.mul_apply]
    rw [← convex_measure_eq_lem_2084, map_inv]
    group
theorem matrix_linear_eq_lem_5044 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : AlgClosureLoc6 p) :
    X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) * X.artinGaloisDef_1432 0 u D t = X.artinGaloisDef_1432 0 (u + u a • convexMeasureDef_40 b) D t * X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) := by
  unfold artinGaloisDef_1432
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : MatrixLinearNs2532 (X.matrixLinearDef_216 0) (X.a (convexMeasureDef_476 a (convexMeasureDef_40 b))) := X.matrix_linear_ne_zero_lem_80 (X.sum_mem_lem_1464 (matrix_linear_prop_lem_2042 fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (convexMeasureDef_476 a (convexMeasureDef_40 b))) (convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (Units.mk0 t ht))) := hc.matrix_linear_eq_lem_7898 p D _
  have h₂ := congrArg X.a (matrix_linear_eq_lem_3938 ha (w := convexMeasureDef_40 b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem matrix_linear_eq_zero_lem_1160 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → AlgClosureLoc6 p) (𝔴 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (convexMeasureDef_476 a (convexMeasureDef_40 b))) • X.IsPolynomialRingsExistsPred10 𝔴 D i =
      X.IsPolynomialRingsExistsPred10 (𝔴.flatMap fun x => [x, (x.1 a • convexMeasureDef_40 b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, prime_eq_lem_174]
    split_ifs
    · exact one_smul _ _
    · rw [X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), submodule_eq_lem_302, matrix_linear_eq_lem_12624, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, matrix_linear_eq_lem_3348, matrix_linear_eq_lem_3348, matrix_linear_eq_lem_3348, ← ih]
    by_cases hs : s i = 0
    · simp [hs, convex_measure_eq_lem_7370]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.matrix_linear_eq_lem_5044 ha hb hab, convex_measure_eq_lem_1756, mul_assoc]
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
