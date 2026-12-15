import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.MatrixLinear.ProjectiveVarietiesMatrixEq2276
import Proofs.MatrixLinear.MatrixLinearNs1582MatrixLinearLt
import Proofs.MatrixLinear.ArtinGaloisNs2432MatrixEq776
import Proofs.MatrixLinear.PolynomialRingsNs58SubmoduleAbsSubmodule
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq
import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2340
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ProjectiveVarieties
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 Lie artinGaloisDef_132 absDef_314)
open OptimalSubvarieties (matrixLinearDef_806 zmodDef_96 absDef_574 matrixMatrixDef_14 submoduleDef_192)
open MatrixLinearNs642.B (contDef_18 submoduleZmodSubmoduleDef complex_analytic_eq_lem_734 sum_eq_lem_630 matrix_linear_eq_lem_11976 matrix_eq_lem_1214)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

def mvpoly_poly_eq_lem_12 {R : Type} [Zero R] (A : AbelianHeightsNs14 (g + r) R) (C : AbelianHeightsNs14 g' R) : AbelianHeightsNs14 (g + g' + (r + 0)) R := matrixLinearDef_806 (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : AbelianHeightsNs14 (g + r) R) (C C' : AbelianHeightsNs14 g' R)
theorem matrix_linear_eq_zero_lem_492 : mvpoly_poly_eq_lem_12 A C + mvpoly_poly_eq_lem_12 A' C' = mvpoly_poly_eq_lem_12 (A + A') (C + C') := OptimalSubvarieties.ArtinGaloisNs2432.matrix_abs_lt_lem_58 (g := g') (r := 0) A A' C C'
theorem matrix_linear_eq_zero_lem_1420 : mvpoly_poly_eq_lem_12 A C - mvpoly_poly_eq_lem_12 A' C' = mvpoly_poly_eq_lem_12 (A - A') (C - C') := OptimalSubvarieties.ArtinGaloisNs2432.matrix_abs_lt_lem_12 (g := g') (r := 0) A A' C C'
theorem matrix_linear_eq_zero_lem_1204 (t : R) : t • mvpoly_poly_eq_lem_12 A C = mvpoly_poly_eq_lem_12 (t • A) (t • C) := OptimalSubvarieties.ArtinGaloisNs2432.matrix_abs_eq_zero_lem_8 (g := g') (r := 0) A C t
theorem matrix_linear_eq_zero_lem_722 : mvpoly_poly_eq_lem_12 A C * mvpoly_poly_eq_lem_12 A' C' = mvpoly_poly_eq_lem_12 (A * A') (C * C') := OptimalSubvarieties.LT.CoreArithmeticNs2556.core_arithmetic_eq_lem_15854 (g := g') (r := 0) A A' C C'
theorem matrix_linear_eq_lem_3138 {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (mvpoly_poly_eq_lem_12 A C).map f = mvpoly_poly_eq_lem_12 (A.map f) (C.map f) :=
  OptimalSubvarieties.LT.CoreArithmeticNs2556.core_arithmetic_eq_lem_9640 (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem matrix_linear_iff_lem_1252 (h : mvpoly_poly_eq_lem_12 A C = mvpoly_poly_eq_lem_12 A' C') : A = A' ∧ C = C' := OptimalSubvarieties.ArtinGaloisNs2432.matrix_linear_eq_lem_8598 (g := g') (r := 0) h
end
theorem core_arithmetic_eq_lem_14890 {σ : ArtinGaloisNs1088 g'} : σ ∈ absDef_574 g' 0 ↔ σ ∈ absDef_314 g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem mvpoly_poly_mem_lem_80 (a : CoreArithmeticStruct268) {σ : ArtinGaloisNs1088 g'} (h : σ ∈ absDef_314 g') : OptimalSubvarieties.matrixLinearDef_1292 (g := g') (r := 0) σ = matrixMatrixDef_14 (artinGaloisDef_132 σ) := by
  have := congrArg OptimalSubvarieties.artin_galois_mem_lem_1100 (a.l.val_fld_5166 g' 0 σ (core_arithmetic_eq_lem_14890.2 h)).2.2.1
  rw [((a.l.val_fld_388 g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem matrix_iff_lem_42 (𝔥 : Lie (g + r)) : OptimalSubvarieties.subsetEqualIndicator g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem IsCoreArithmeticEqPred2 {k : ℕ} {x : IsPolynomialRingsEqPred490 k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : mvpoly_poly_eq_lem_10 ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ mvpoly_poly_eq_lem_10 x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show mvpoly_poly_eq_lem_10 ((2 : ℝ) • x) = (2 : ℂ) • mvpoly_poly_eq_lem_10 x from funext fun i => by simp [mvpoly_poly_eq_lem_10]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (c : MatrixLinearNs642.CombinatoricsGraphNs30 B.D.L B.D.y₀ g' m)
theorem matrix_eq_lem_1662 (x : IsPolynomialRingsEqPred490 B.D.n ℝ) : matrixMatrixDef_14 (c.matrixLinearDef_28 x) = contDef_18 ℂ c (mvpoly_poly_eq_lem_10 ((2 : ℝ) • x)) + submoduleZmodSubmoduleDef ℂ c (mvpoly_poly_eq_lem_10 c.t) := by
  rw [MatrixLinearNs642.B.abs_exists_lem_170, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [matrixMatrixDef_14, complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply, mvpoly_poly_eq_lem_10]
theorem matrix_eq_lem_1352 (x w) : (contDef_18 ℂ c x + submoduleZmodSubmoduleDef ℂ c w).map re = contDef_18 ℝ c (re ∘ x) + submoduleZmodSubmoduleDef ℝ c (re ∘ w) := by
  ext; simp [complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply]
theorem matrix_eq_lem_2960 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (contDef_18 ℂ c x + submoduleZmodSubmoduleDef ℂ c w).map φ = contDef_18 ℚ c (φ ∘ x) + submoduleZmodSubmoduleDef ℚ c (φ ∘ w) := by
  ext; simp [complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def PolynomialRingsNs1248 (R : Type) [Field R] : (IsPolynomialRingsEqPred490 n R × IsPolynomialRingsEqPred490 m R) →ₗ[R] AbelianHeightsNs14 (g + g' + (r + 0)) R where
  toFun p := mvpoly_poly_eq_lem_12 (ex R e.ρ p.1) (contDef_18 R c (mvpolyPolyMvpolyDef_106 R e.α *ᵥ p.1) + submoduleZmodSubmoduleDef R c p.2)
  map_add' p q := by
    simp only [matrix_linear_eq_zero_lem_492, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [matrix_linear_eq_zero_lem_1204, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem SubmoduleMatrixStruct (x w) : PolynomialRingsNs1248 e c ℚ (x, w) = mvpoly_poly_eq_lem_12 (e.ρ x) (contDef_18 ℚ c (e.α *ᵥ x) + submoduleZmodSubmoduleDef ℚ c w) := congrArg (mvpoly_poly_eq_lem_12 · _) (matrix_linear_eq_of_matrix_lem_386 e.ρ LinearMap.id x)
theorem matrix_linear_eq_lem_4590 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (PolynomialRingsNs1248 e c ℂ (x, w)).map φ = PolynomialRingsNs1248 e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [SubmoduleMatrixStruct, ← matrix_linear_eq_of_matrix_lem_386, ← matrix_linear_eq_zero_lem_1356, ← matrix_eq_lem_2960]; exact matrix_linear_eq_lem_3138 _ _ _ φ.map_zero
theorem matrix_linear_eq_lem_8882 (x w y v) : ⁅PolynomialRingsNs1248 e c ℚ (x, w), PolynomialRingsNs1248 e c ℚ (y, v)⁆ = PolynomialRingsNs1248 e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, SubmoduleMatrixStruct, SubmoduleMatrixStruct, SubmoduleMatrixStruct, matrix_linear_eq_zero_lem_722, matrix_linear_eq_zero_lem_722, matrix_linear_eq_zero_lem_1420, MatrixLinearNs642.B.matrix_linear_eq_lem_2164, (e.matrix_linear_le_of_matrix_lem_2 x).2.2, matrix_linear_exists_lem_424, map_zero, add_zero (contDef_18 ℚ c _)]
theorem matrix_linear_eq_lem_1200 {x w y v} (h : PolynomialRingsNs1248 e c ℚ (x, w) = PolynomialRingsNs1248 e c ℚ (y, v)) : x = y := by
  rw [SubmoduleMatrixStruct, SubmoduleMatrixStruct] at h
  exact inj e (matrix_linear_iff_lem_1252 h).1 (matrix_linear_eq_lem_11976 c B.D.mem (matrix_eq_lem_1214 c w) (matrix_eq_lem_1214 c v) (matrix_linear_iff_lem_1252 h).2)
def CoreArithmeticNs1540 (D : SchemesCurvesNs262 n) (U : MatrixLinearNs1520 n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem matrix_linear_eq_lem_6136 : CoreArithmeticNs1540 D ⊤ := fun _ _ _ _ => trivial
theorem matrix_linear_eq_lem_2968 : CoreArithmeticNs1540 D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : MatrixLinearNs1520 n} (u : CoreArithmeticNs1540 D U)
def hU_2 : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (PolynomialRingsNs1248 e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (matrix_linear_eq_lem_8882 e c p.1 p.2 q.1 q.2).symm⟩ }
theorem matrix_linear_iff_lem_206 {A} : A ∈ hU_2 e c u ↔ ∃ x ∈ U, ∃ w, PolynomialRingsNs1248 e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem matrix_linear_iff_lem_88 {x w} : PolynomialRingsNs1248 e c ℂ (x, w) ∈ OptimalSubvarieties.core_arithmetic_le_lem (hU_2 e c u) ↔ x ∈ submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ)) := by
  rw [OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52, MatrixLinearNs1582.matrix_linear_mem_of_submodule_lem_118]
  refine forall_congr' fun φ => ?_
  rw [matrix_linear_eq_lem_4590, matrix_linear_iff_lem_206]
  exact ⟨fun ⟨y, a, v, h⟩ => matrix_linear_eq_lem_1200 e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem submodule_le_lem_38 : OptimalSubvarieties.core_arithmetic_le_lem (hU_2 e c u) ≤ LinearMap.range (PolynomialRingsNs1248 e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(matrix_det_eq_lem_2 ℂ p.1, matrix_det_eq_lem_2 ℂ p.2), matrix_eq_zero_lem_182 fun φ => ?_⟩
  have k : ∀ {N} (x : IsPolynomialRingsEqPred490 N ℚ), φ ∘ matrix_det_eq_lem_2 ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [matrix_linear_eq_lem_4590, k, k, ← Prod.smul_mk, map_smul, ← matrix_linear_eq_of_matrix_lem_24, one_smul]; rfl)
variable (a : CoreArithmeticStruct268)
include a
theorem matrix_linear_eq_of_matrix_lem_4 : ∀ A ∈ hU_2 e c u, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (matrix_linear_iff_lem_206 e c u).1 h
  obtain ⟨s, t, k⟩ := (e.matrix_linear_le_of_matrix_lem_2 x).1
  rw [SubmoduleMatrixStruct]
  exact ⟨(OptimalSubvarieties.ArtinGaloisNs2432.matrix_linear_iff_lem_270 (g := g') (r := 0)).2 ⟨s, MatrixLinearNs642.B.submodule_iff_lem_164 c a.G.f.val_fld_4196 _ ((MatrixLinearNs642.B.matrix_linear_iff_lem_690 c _).2 ⟨_, _, rfl⟩)⟩, t,
    (OptimalSubvarieties.ArtinGaloisNs2432.matrix_linear_iff_lem_36 (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : IsPolynomialRingsEqPred490 B.D.n ℝ → ArtinGaloisNs1088 g'} (mvpoly_poly_le_of_submodule_lem : PureShimuraBounds.B.SchemesCurvesNs922 c τ)
include mvpoly_poly_le_of_submodule_lem
theorem matrix_linear_mem_lem_1252 (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : sumDef_8 e τ μ ∈ absDef_574 (g + g') (r + 0) ∧ OptimalSubvarieties.matrixLinearDef_1292 (sumDef_8 e τ μ) = PolynomialRingsNs1248 e c ℂ ((2 * I) • μ, mvpoly_poly_eq_lem_10 c.t) := by
  obtain ⟨x, p, q⟩ := polynomial_rings_nonempty_lem e h
  obtain ⟨k, -, k'⟩ := (a.l.val_fld_366 g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := mvpoly_poly_le_of_submodule_lem _ x.2
  have s := k.2 ⟨x.1, core_arithmetic_eq_lem_14890.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [mvpoly_poly_mem_lem_80 a o.1.1, o.2, matrix_eq_lem_1662, IsCoreArithmeticEqPred2.2 p, q]; rfl
theorem val_eq_lem_8 (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : OptimalSubvarieties.ConvexMeasureNs1540 (hU_2 e c u) (sumDef_8 e τ μ) ↔ μ ∈ submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ)) := by
  obtain ⟨p, q⟩ := matrix_linear_mem_lem_1252 e a mvpoly_poly_le_of_submodule_lem h
  rw [OptimalSubvarieties.ConvexMeasureNs1540, and_iff_right p, and_iff_right (matrix_linear_eq_of_matrix_lem_4 e c u a), q, matrix_linear_iff_lem_88, Submodule.smul_mem_iff _ (by simp)]
variable (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100)
include pt
theorem combinatorics_graph_eq_lem_462 {T} (h : OptimalSubvarieties.ConvexMeasureNs1540 (hU_2 e c u) T) : T ∈ sumDef_8 e τ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := submodule_le_lem_38 e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := OptimalSubvarieties.ArtinGaloisNs2432.core_arithmetic_eq_lem_17920 (g := g') (r := 0) a.l.val_fld_5166 h.1 k.symm
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := (a.l.val_fld_366 g r g' 0).1 s σ
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := linear_recurrence_eq_lem_486.1 h.1
  obtain ⟨p, q⟩ := matrix_linear_iff_lem_1252 (k.trans (linear_recurrence_eq_lem_500 h.1))
  replace q := q.trans (mvpoly_poly_mem_lem_80 a log_sum_prod_exists_lem.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((OptimalSubvarieties.PolynomialRingsNs58.U.core_arithmetic_mem_lem_390 a.G.f.val_fld_574).2 ⟨log_sum_prod_exists_lem.2, (MatrixLinearNs642.B.matrix_linear_iff_lem_1258 c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (matrix_eq_lem_1352 c _ _)⟩⟩)
  have z := (matrix_mem_of_det_val_lem e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, IsCoreArithmeticEqPred2.1 (matrix_linear_eq_lem_11976 c B.D.mem (matrix_eq_lem_1214 c _) (matrix_eq_lem_1214 c _)
    (q.trans ((congrArg matrixMatrixDef_14 o.2).trans (matrix_eq_lem_1662 c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [sumDef_8, ← z.2]
  exact congrArg (zmodDef_96 (g := g') (r := 0) s) ((a.G.f.val_fld_574 g').2.1 (mvpoly_poly_le_of_submodule_lem x hx).1.1 log_sum_prod_exists_lem.2 ((mvpoly_poly_le_of_submodule_lem x hx).2.trans o.2.symm))
theorem IsAbsExistsPred156 (h : μ ∈ IsAbsExistsPred6 D μ₀ U) : OptimalSubvarieties.ConvexMeasureNs1540 (hU_2 e c u) (sumDef_8 e τ μ) ∧ OptimalSubvarieties.submoduleAbsDef (hU_2 e c u) (sumDef_8 e τ μ) = sumDef_8 e τ '' IsAbsExistsPred6 D μ₀ U := by
  have k := (val_eq_lem_8 e u a mvpoly_poly_le_of_submodule_lem h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.artin_galois_iff_lem_678.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := combinatorics_graph_eq_lem_462 e u a mvpoly_poly_le_of_submodule_lem pt t
    exact ⟨ν, ⟨p, (val_eq_lem_8 e u a mvpoly_poly_le_of_submodule_lem p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (val_eq_lem_8 e u a mvpoly_poly_le_of_submodule_lem p.1).2 p.2
theorem top (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : OptimalSubvarieties.ConvexMeasureNs1540 (hU_2 e c matrix_linear_eq_lem_6136) (sumDef_8 e τ μ) ∧ OptimalSubvarieties.submoduleAbsDef (hU_2 e c matrix_linear_eq_lem_6136) (sumDef_8 e τ μ) = sumDef_8 e τ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := by
  have k : IsAbsExistsPred6 D μ₀ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := Set.ext fun _ => and_iff_left (MatrixLinearNs1582.matrix_linear_mem_of_submodule_lem_118.2 fun _ => trivial)
  exact k ▸ IsAbsExistsPred156 e matrix_linear_eq_lem_6136 a mvpoly_poly_le_of_submodule_lem pt (k.ge h)
theorem abs_le_of_sum_lem {𝔩 T} (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T) (s : OptimalSubvarieties.submoduleAbsDef 𝔩 T ⊆ sumDef_8 e τ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    ∃ U, CoreArithmeticNs1540 D U ∧ (IsAbsExistsPred6 D μ₀ U).Nonempty ∧ OptimalSubvarieties.submoduleAbsDef 𝔩 T = sumDef_8 e τ '' IsAbsExistsPred6 D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : MatrixLinearNs1520 n, ∀ x, x ∈ U ↔ ∃ w, PolynomialRingsNs1248 e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (PolynomialRingsNs1248 e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : CoreArithmeticNs1540 D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, matrix_linear_eq_lem_8882 e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : OptimalSubvarieties.submoduleAbsDef 𝔩 T ⊆ sumDef_8 e τ '' IsAbsExistsPred6 D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.artin_galois_iff_lem_678.1 t).2.2
    rw [(matrix_linear_mem_lem_1252 e a mvpoly_poly_le_of_submodule_lem p).2, OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (MatrixLinearNs1582.matrix_linear_mem_of_submodule_lem_118.2 fun φ => (hU' _).2 ⟨_, matrix_linear_eq_lem_4590 e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (OptimalSubvarieties.matrix_linear_mem_lem_1500 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a mvpoly_poly_le_of_submodule_lem pt p.1
  obtain ⟨-, mt, norm_sum_eq_lem_28, nz, -, un⟩ := (a.l.val_fld_3830 _ _).2.2 _ h.1
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have h_le_hyp_3226 := fun 𝔩 h => (a.l.val_fld_546 (g + g') (r + 0) 𝔩 (sumDef_8 e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ hU_2 e c matrix_linear_eq_lem_6136, ∀ Z ∈ hU_2 e c matrix_linear_eq_lem_2968, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (matrix_linear_iff_lem_206 e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (matrix_linear_iff_lem_206 e c _).1 q
    rw [matrix_linear_eq_lem_8882, mulVec_zero]; exact map_zero _
  have matrix_linear_mem_lem_1776 := (nz _ (matrix_linear_eq_of_matrix_lem_4 e c matrix_linear_eq_lem_2968 a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have matrix_linear_ne_zero_lem_38 := ((h_le_hyp_3226 _ matrix_linear_mem_lem_1776 _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (OptimalSubvarieties.submodule_exists_lem_20 (show hU_2 e c matrix_linear_eq_lem_2968 ≤ hU_2 e c matrix_linear_eq_lem_6136 from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(matrix_linear_mem_lem_1252 e a mvpoly_poly_le_of_submodule_lem q).2, (matrix_linear_mem_lem_1252 e a mvpoly_poly_le_of_submodule_lem p.1).2, ← map_sub, Prod.mk_sub_mk, matrix_linear_iff_lem_88, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      MatrixLinearNs1582.matrix_linear_mem_of_submodule_lem_118] at this
    rw [sub_eq_zero.1 (matrix_eq_zero_lem_294 this)]
    exact OptimalSubvarieties.matrix_linear_mem_lem_1500 _ h.1).trans ((OptimalSubvarieties.finrank_submodule_le_lem_6 inf_le_right _).trans core_arithmetic_eq_lem_20322.le)
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := (h_le_hyp_3226 _ (h_le_hyp_3226 _ (norm_sum_eq_lem_28 _ h).1 _ (norm_sum_eq_lem_28 _ t1).1).1 _ matrix_linear_mem_lem_1776).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at matrix_linear_ne_zero_lem_38
  rw [← (IsAbsExistsPred156 e u a mvpoly_poly_le_of_submodule_lem pt p).2]
  refine (OptimalSubvarieties.submodule_exists_lem_20 (fun A k => ?_) _).trans ((h_le_hyp_3226 _ core_arithmetic_le_lem_1694 _ (norm_sum_eq_lem_28 _ h).1).2.2.2.1.2
    (le_trans (by omega) (OptimalSubvarieties.finrank_submodule_le_lem_6 (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (matrix_linear_iff_lem_206 e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ hU_2 e c matrix_linear_eq_lem_2968) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ hU_2 e c matrix_linear_eq_lem_6136) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end MixedShimuraBounds.MatrixLinearNs2340
