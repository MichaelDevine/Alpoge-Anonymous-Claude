import Proofs.AbelianHeights.AbcStatementNaturalRadical
import Proofs.AbelianHeights.GoodReductionNormInfPlacePart2
import Proofs.TorusFourier.CoreArithmeticNs2522DetNeZero
import Proofs.SchemesCurves.CoreArithmeticNs2522WittSubspaceNs1084Part2
import Proofs.ArtinGalois.CoreArithmeticNs2522WittSubspaceLe
import Proofs.MatrixLinear.MatrixLinearNs122LogHeightSum
import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Height

def ArtinGaloisNs2078 (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure CombinatoricsGraphNs30 (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : MatrixStruct42 (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  absDef_314 : ComplexAnalyticNs12 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = wittSubspaceDef_170 l
  exponent : ∀ l, map (k • wittSubspaceDef_170 l) = 0
  conjugate : ∀ σ : Γ, ∃ F, ComplexAnalyticNs112 Ω 1 F ∧
    (∀ l, map l = 0 → complex_analytic_prop_lem_48 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (matrixDef_518 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (16 * wittSubspaceDef_82
          (U a) (U b))

namespace CombinatoricsGraphNs30

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : CombinatoricsGraphNs30 g k C Γ)

def CoreArithmeticNs218 (F : MatrixStruct42 (Fin g) → ℂ) : Prop :=
  ComplexAnalyticNs112 X.Ω 1 F ∧ ∀ l, X.map l = 0 → complex_analytic_prop_lem_48 1 (16 • l) F = F

def MatrixLinearNs944 (σ : Γ) (F F' : MatrixStruct42 (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def matrix_linear_prop_lem_16 (b : CoreArithmeticStruct10 (Fin g) (16 * k)) : MatrixStruct42 (Fin g) → ℂ :=
  if TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 b) then complex_analytic_prop_lem_48 1 (matrixDef_680 b)
    (matrixDef_518 X.Ω) else 0

structure CombinatoricsGraphNs2 (M B : ℕ) (ω : ℂ) : Prop where
  low : ArtinGaloisNs2078 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure MatrixLinearNs2268 (M B : ℕ) (F : MatrixStruct42 (Fin g) → ℂ) : Prop where
  core_arithmetic_prop_lem_1492 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → ArtinGaloisNs2078 B (F x)

structure SchemesCurvesNs554 {ι : Type} (ψ : ι → MatrixStruct42 (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.CoreArithmeticNs218 (ψ i)
  matrix_linear_eq_lem_2868 : ∀ σ i, X.MatrixLinearNs944 σ (ψ i) (ψ i)
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ b, X.matrix_linear_prop_lem_16 b ∈ Submodule.span ℂ (Set.range ψ)

structure IsModel {ι : Type} [Fintype ι] (ψ : ι → MatrixStruct42 (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : ComplexAnalyticNs28 f Λ
  mem_iff : ∀ a, matrixDef_640 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (matrixDef_640 X.Ω a) = c • fun i => ψ i (16 • a)

end CombinatoricsGraphNs30

def SchemesCurvesNs684.AbelianHeightsNs8 {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k : ℕ}
    (F : SchemesCurvesNs684 A e g)
    (X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462))) (schemesCurvesDef_498 (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ matrixDef_640 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).schemesCurvesDef = CategoryTheory.CategoryStruct.comp
      (schemesCurvesDef_142 (σ.1 : ℂ →+* ℂ)) P.schemesCurvesDef

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open AbcStatement Arithmetic2.GoodReduction in
private theorem log_height_finrank_iff_lem {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem artin_galois_prop_lem_2378 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem ArtinGaloisNs2078.core_arithmetic_le_lem_1182 (h : ArtinGaloisNs2078 B z) (h' : ArtinGaloisNs2078 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := artin_galois_prop_lem_2378 i j
  rw [log_height_finrank_iff_lem] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    log_height_finrank_iff_lem.2 ((Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410 φ x).trans_le hx),
    log_height_finrank_iff_lem.2 ((Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410 ψ y).trans_le hy)⟩

theorem ArtinGaloisNs2078.mono (h : ArtinGaloisNs2078 B z) (hB : B ≤ B') : ArtinGaloisNs2078 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem ArtinGaloisNs2078.map (h : ArtinGaloisNs2078 B z) (σ : RingAut ℂ) : ArtinGaloisNs2078 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem ArtinGaloisNs2078.polynomial_rings_eq_lem_8 (h : ArtinGaloisNs2078 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem ArtinGaloisNs2078.log_height_finrank_le_lem_36 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : ArtinGaloisNs2078 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := artin_galois_prop_lem_2378 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [log_height_finrank_iff_lem] at hy ⊢
  rwa [← Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410 φ, hxy, Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410]

theorem ArtinGaloisNs2078.mul (h : ArtinGaloisNs2078 B z) (h' : ArtinGaloisNs2078 B' w) : ArtinGaloisNs2078 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.core_arithmetic_le_lem_1182 h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem ArtinGaloisNs2078.add (h : ArtinGaloisNs2078 B z) (h' : ArtinGaloisNs2078 B' w) : ArtinGaloisNs2078 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.core_arithmetic_le_lem_1182 h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem prod_eq_lem_232 (t : ℕ) : ArtinGaloisNs2078 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    log_height_finrank_iff_lem.2 (Arithmetic2.GoodReduction.log_abs_le_lem_140 t)⟩

theorem ArtinGaloisNs2078.sum_prod_mem_of_mvpoly_poly_lem {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, ArtinGaloisNs2078 B (z j)) : ArtinGaloisNs2078 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem ArtinGaloisNs2078.core_arithmetic_prop_lem_8 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, ArtinGaloisNs2078 B (z j)) :
    ArtinGaloisNs2078 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using prod_eq_lem_232 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem ArtinGaloisNs2078.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    ArtinGaloisNs2078 B (ω j))
    (h' : ∀ j, ArtinGaloisNs2078 B' (z j)) : ArtinGaloisNs2078 (abelianHeightsDef_662 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : ArtinGaloisNs2078 (B * B + B') (ω j ^ i * z j) := by
    have p := ArtinGaloisNs2078.sum_prod_mem_of_mvpoly_poly_lem (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (ArtinGaloisNs2078.core_arithmetic_prop_lem_8 term).mono ?_
  rw [abelianHeightsDef_662]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem log_height_finrank_card_le_lem_2 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, ArtinGaloisNs2078 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := MatrixLinearNs122.log_height_sum_le_lem_32 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).log_height_finrank_le_lem_36

end CoreArithmeticNs2522

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open CategoryTheory

variable {K : schemesCurvesDef_174} [NumberField K] {A A' : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem SchemesCurvesNs684.matrix_eq_lem_1502 (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : ConvexMeasureNs60 g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem MatrixLinearNs2484.schemes_curves_eq_of_matrix_lem {P : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ} {j : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ}
    (p : MatrixLinearNs2484 P j)
    {c : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem SchemesCurvesNs684.schemes_curves_eq_lem_80 (F : SchemesCurvesNs684 A e g) (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl : SchemesCurvesStruct194 A →+ _) :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem SchemesCurvesNs18.schemes_curves_prop_lem_950 (h : SchemesCurvesNs18) (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : primeDef_36 K) (P : SchemesCurvesStruct194 A) (P' : SchemesCurvesStruct194 A') z w,
      IsOfFinAddOrder P → SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp z →
      SchemesCurvesGaloisNs2.schemesCurvesDef_528 A' e rfl P' = F'.exp (T z) →
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl (s • P) = F.exp w →
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 A' e rfl (s • P') = F'.exp (T w)) :
    Isomorphic A A' := by
  obtain ⟨a, ha⟩ := F.matrix_eq_lem_1502 F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.matrix_eq_lem_1502 F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.val_fld_1082.schemes_curves_eq_of_matrix_lem ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.core_arithmetic_exists_lem_774 F' linear
  have value : ∀ q, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A' e rfl : SchemesCurvesStruct194 A' →+ _) :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.prop_fld_370 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.schemes_curves_eq_lem_80 N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem schemes_curves_eq_of_scheme_lem_120 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : mvpolyPolyDef_778 P (f ⁻¹ᵁ U) (f.app U s) = mvpolyPolyDef_778 (P ≫ f) U s := by
  unfold mvpolyPolyDef_778
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : WittSubspaceNs1084 Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def WittSubspaceNs1084.tensorLiouvilleDef_10 : WittSubspaceNs1084 X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  ratio_self j := by rw [c.ratio_self, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [schemes_curves_eq_of_scheme_lem_120, schemes_curves_eq_of_scheme_lem_120, schemes_curves_eq_of_scheme_lem_120]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [schemes_curves_eq_of_scheme_lem_120]
    exact hp R e (P ≫ f.hom) hP

theorem WittSubspaceNs1084.schemes_curves_iff_lem_212 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.tensorLiouvilleDef_10 f).SchemesCurvesNs414 P x ↔ c.SchemesCurvesNs414 (P ≫ f.hom.left) x := by
  simp only [WittSubspaceNs1084.SchemesCurvesNs414, WittSubspaceNs1084.tensorLiouvilleDef_10, schemes_curves_eq_of_scheme_lem_120]
  rfl

end

omit [NumberField K] in
theorem SchemesCurvesNs802.schemes_curves_prop_lem_350 {H : ℕ} {p : K → Prop} (h : SchemesCurvesNs802 H p A')
    (i : Isomorphic A A') :
    SchemesCurvesNs802 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : SchemesCurvesStruct194 A, (φ P).schemesCurvesDef = P.schemesCurvesDef ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.tensorLiouvilleDef_10 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.schemes_curves_iff_lem_212, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.schemes_curves_iff_lem_212 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.schemesCurvesDef_356 ≫ f.inv), (c.schemes_curves_iff_lem_212 f _ y).2 ?_⟩
    have : P.schemesCurvesDef = ((P.schemesCurvesDef_356 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry

variable {K : schemesCurvesDef_174} [NumberField K] {A A' : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : CombinatoricsGraphNs30 g k C Γ}
  {ψ : ι → MatrixStruct42 (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem CombinatoricsGraphNs30.IsModel.tor (h : X.IsModel ψ f Λ)
    (core_arithmetic_prop_lem_1492 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      SchemesCurvesNs270 e Λ f := by
  obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => PolynomialRingsNs24.matrix_linear_exists_lem_1038 e
    (core_arithmetic_prop_lem_1492 i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem CombinatoricsGraphNs30.IsModel.artin_galois_eq_lem_36 (h : X.IsModel ψ f Λ) (s : X.SchemesCurvesNs554 ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : MatrixStruct42 (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      IsSchemesCurvesExistsPred74 f σ.1 (matrixDef_640 X.Ω a) (matrixDef_640 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (matrixDef_640 X.Ω (n • b')) (matrixDef_640 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.matrix_linear_eq_lem_2868 σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem CombinatoricsGraphNs30.IsModel.schemes_curves_exists_lem_314 (h : X.IsModel ψ f Λ) (s : X.SchemesCurvesNs554 ψ)
    (tor : SchemesCurvesNs270 e Λ f) (σ : Γ) :
    ∃ φ, IsSchemesCurvesPropPred30 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_152 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine AbelianHeightsNs338.schemes_curves_prop_lem_1304 tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.artin_galois_eq_lem_36 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.artin_galois_eq_lem_36 s n₀ ha ha', h.artin_galois_eq_lem_36 s n₀ hb hb', h.artin_galois_eq_lem_36 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem abelian_heights_exists_lem_34 [Fintype ι] (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18)
    {F : SchemesCurvesNs684 A e g}
    {X : CombinatoricsGraphNs30 g k _ _} (cover : F.AbelianHeightsNs8 X) {ψ : ι → MatrixStruct42 (Fin g) →
      ℂ} {f Λ} (s : X.SchemesCurvesNs554 ψ) (h : X.IsModel ψ f Λ)
    (core_arithmetic_prop_lem_1492 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : SchemesCurvesStruct128 K) (c : WittSubspaceNs1084 A'.X ι), Isomorphic A A' ∧
      (∀ y : ι → ArtinGaloisStruct462, (e ∘ y = fun i => ψ i 0) →
        c.SchemesCurvesNs414 (0 : SchemesCurvesStruct194 A').schemesCurvesDef y) ∧
      ∀ y : ι → ArtinGaloisStruct462, (∃ P : SchemesCurvesStruct194 A', c.SchemesCurvesNs414 P.schemesCurvesDef y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) core_arithmetic_prop_lem_1492
  obtain ⟨B, c, u, hu⟩ := tor.surj_exists_lem_12 K fun σ hσ =>
    h.schemes_curves_exists_lem_314 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : schemesCurvesDef_674 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_eq_lem_102 tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.schemes_curves_eq_lem_3046 tor (w := F'.exp) ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (matrixDef_640 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → ArtinGaloisStruct462) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : SchemesCurvesStruct92 B, c.SchemesCurvesNs540 Q.schemesCurvesDef y ∧ SchemesCurvesPointsNs2.schemesCurvesDef_528 B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      SchemesCurvesNs208.SchemesCurvesNs540.core_arithmetic_prop_lem_28 c (algebraMap K ArtinGaloisStruct462) e (P := (u z).schemesCurvesDef_356)
      ((hu.co z).schemes_curves_eq_lem_2854.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, SchemesCurvesPointsNs2.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.schemes_curves_prop_lem_950 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_7670 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.schemes_curves_eq_lem_2074 (g := γ) hσ (hQ'.trans ha') _).2 (h.artin_galois_eq_lem_36 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (SchemesCurvesGaloisNs2.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change schemesCurvesDef_142 (σ : ℂ →+* ℂ) ≫ schemesCurvesDef_142 e ≫ Q.schemesCurvesDef = schemesCurvesDef_142 e ≫ schemesCurvesDef_142
      (γ.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ Q.schemesCurvesDef
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (schemesCurvesDef_142 · ≫ Q.schemesCurvesDef) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      schemes_curves_eq_of_inj_lem_12 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (SchemesCurvesPointsNs2.schemesCurvesDef_528 B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).schemes_curves_eq_lem_2854.1 (SchemesCurvesNs208.SchemesCurvesNs540.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end CoreArithmeticNs2522

end
