import Proofs.MatrixLinear.ProjectiveVarietiesMatrixLinearEqPart14
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open MatrixLinearNs2372 (artinGaloisDef_1040 PolynomialRingsNs660 AbelianHeightsNs14 artinGaloisDef_132 combinatoricsGraphDef_32)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 core_arithmetic_eq_lem_17920 combinatorics_graph_eq_lem_20 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

def IsMatrixCardAbsExistsPred {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix a b ℚ) : IsPolynomialRingsEqPred490 n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => mvpolyPolyMvpolyDef_106 R (f (Pi.single i 1))
theorem matrix_linear_eq_of_matrix_lem_386 {R : Type} [Field R] [CharZero R] {a b : Type} (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact matrix_linear_eq_of_matrix_lem_24 φ _ _
section
variable {R : Type} [Field R] (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R) (S c d : MatrixLinearNs1734 r R)
theorem matrix_linear_eq_lem_11410 : (core_arithmetic_eq_lem_17920 a v v' S c d).submatrix (matrix_linear_eq_lem_9940 g r ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) = v := by ext; simp [core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_lem_13098 : (core_arithmetic_eq_lem_17920 a v v' S c d).submatrix (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) = S := by ext; simp [core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_lem_10462 (t : R) (j : Fin r) : linearRecurrenceDef t a v S (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = t := by simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_zero_lem_1312 : matrixLinearDef_962 0 v = 0 ∧ matrixLinearDef_962 v 0 = 0 ∧ matrixLinearDef_962 v v = 0 := by simp [matrixLinearDef_962]
end
theorem matrix_linear_prop_lem_1692 {q : ℚ} {γ : AbelianHeightsNs14 g ℚ} {b : MatrixLinearNs2262 g r ℚ} {c : MatrixLinearNs1734 r ℚ} (h : ArtinGaloisNs846 q (γ - 1)) (h' : ArtinGaloisNs846 q b) (k : ArtinGaloisNs846 q (bᵀ * J (Fin g) ℚ * γ))
    (k' : ArtinGaloisNs846 q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : ArtinGaloisNs846 q (combinatorics_graph_eq_lem_20 γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem matrix_linear_eq_lem_5636 : ArtinGaloisNs846 1 (J (Fin g) ℚ) := .core_arithmetic_eq_lem_17920 matrix_eq_lem_2054 matrix_linear_le_lem_66.mvpoly_poly_eq_lem_14 matrix_linear_le_lem_66 matrix_eq_lem_2054
theorem abs_lt_lem_526 {R : Type} [Field R] [CharZero R] : mvpolyPolyMvpolyDef_106 R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [mvpolyPolyMvpolyDef_106, J, one_apply, apply_ite]
theorem matrix_linear_eq_lem_13044 {R : Type} [CommRing R] {A : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold PolynomialRingsNs660 at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
def core_arithmetic_eq_lem_60 : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ := IsMatrixCardAbsExistsPred (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def coreArithmeticDef_584 : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ := IsMatrixCardAbsExistsPred (matrix_linear_eq_lem_9940 g r ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def mvpolyPolyIdealDef_138 : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] MatrixLinearNs1734 r ℚ := IsMatrixCardAbsExistsPred (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def core_arithmetic_eq_lem_154 (j : Fin r) : Matrix (artinGaloisDef_1040 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ coreArithmeticDef_584 e)
def MatrixLinearNs2386 (F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ) : Prop := ∑ j, core_arithmetic_eq_lem_154 e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * core_arithmetic_eq_lem_154 e j = if i = j then PolynomialRingsNs244 D ℚ else 0
theorem matrix_iff_lem_28 (j : Fin r) (x : IsPolynomialRingsEqPred490 n ℚ) : core_arithmetic_eq_lem_154 e j *ᵥ x = fun i => coreArithmeticDef_584 e x i j := by rw [← toLin'_apply, core_arithmetic_eq_lem_154, toLin'_toMatrix']; rfl
theorem linear_recurrence_iff_lem_94 {A : AbelianHeightsNs14 g ℚ} {x y : IsPolynomialRingsEqPred490 n ℚ} : A * coreArithmeticDef_584 e x = coreArithmeticDef_584 e y ↔ ∀ j, A *ᵥ core_arithmetic_eq_lem_154 e j *ᵥ x = core_arithmetic_eq_lem_154 e j *ᵥ y := by
  simp only [matrix_iff_lem_28]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : IsPolynomialRingsEqPred490 n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem coeffSumDef_2 : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem matrix_linear_exists_lem_424 (x y : IsPolynomialRingsEqPred490 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.matrix_linear_le_of_matrix_lem_2 x).2.1, mulVec_mulVec]
variable {x y : IsPolynomialRingsEqPred490 n ℚ} {k : ℕ}
theorem matrix_linear_eq_zero_lem_952 (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := coeffSumDef_2 e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ matrix_linear_mem_lem_2370 B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := matrix_eq_lem_1636 (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← matrix_linear_exists_lem_424, ← matrix_linear_exists_lem_424, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 B.D.mem) (funext fun i => ?_)
  have := matrix_linear_exists_lem_22 (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (matrix_abs_lt_lem_2 _), z _ _ (prod_eq_lem_6 _), z _ _ (log_sum_prod_exists_lem _)]
  simp
theorem matrix_linear_eq_lem_1908 (x : IsPolynomialRingsEqPred490 n ℚ) : e.α *ᵥ CoreArithmeticNs20 D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_952 e (k := 0) (prod_eq_lem_6 x), matrix_linear_eq_zero_lem_952 e (k := 1) (log_sum_prod_exists_lem x), add_zero, add_zero]
theorem matrix_linear_iff_lem_1118 : e.α *ᵥ x = 0 ↔ CoreArithmeticNs20 D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := coeffSumDef_2 e
  refine ⟨fun h => matrix_eq_lem_776 fun v => ?_, fun h => matrix_linear_eq_zero_lem_210 B.D.mem (matrix_eq_lem_776 fun v => ?_)⟩
  · rw [matrix_linear_eq_lem_8710, ← mulVec_mulVec, e.inj.2.2.2 _ (matrix_abs_lt_lem_2 x) ((matrix_linear_eq_lem_1908 e x).trans h) _ (matrix_abs_lt_lem_2 v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← matrix_linear_exists_lem_424, ← matrix_linear_eq_lem_1908, mulVec_mulVec _ (CoreArithmeticNs20 D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem matrix_linear_iff_lem_906 : e.α *ᵥ D.w = 0 := (matrix_linear_iff_lem_1118 e).2 (matrix_eq_lem_776 fun v => by
  rw [matrix_linear_eq_lem_8710, ← mulVec_mulVec, show CoreArithmeticNs20 D ℚ *ᵥ D.w = D.w from (matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158).1, show ad D.L ℚ D.w *ᵥ _ = _ from matrix_abs_lt_lem_2 v]; simp)
variable (a : CoreArithmeticStruct268)
include a
theorem core_arithmetic_eq_lem_304 {t A v S} (h : e.ρ x = linearRecurrenceDef t A v S) : core_arithmetic_eq_lem_60 e x = A ∧ coreArithmeticDef_584 e x = v ∧ mvpolyPolyIdealDef_138 e x = S :=
  ⟨(congrArg OptimalSubvarieties.artin_galois_mem_lem_1100 h).trans ((a.l.val_fld_388 g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (IsMatrixCardAbsExistsPred _ _) h).trans (matrix_linear_eq_lem_11410 ..),
    (congrArg (IsMatrixCardAbsExistsPred _ _) h).trans (matrix_linear_eq_lem_13098 ..)⟩
theorem matrix_linear_exists_lem_734 (x : IsPolynomialRingsEqPred490 n ℚ) : (∃ t, e.ρ x = linearRecurrenceDef t (core_arithmetic_eq_lem_60 e x) (coreArithmeticDef_584 e x) (mvpolyPolyIdealDef_138 e x)) ∧ PolynomialRingsNs660 (core_arithmetic_eq_lem_60 e x) ∧ (mvpolyPolyIdealDef_138 e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.matrix_linear_le_of_matrix_lem_2 x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.val_fld_388 g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := core_arithmetic_eq_lem_304 e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem matrix_linear_eq_lem_9470 (c t : ℚ) (A : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S) : c • linearRecurrenceDef t A v S = linearRecurrenceDef (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.val_fld_388 g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem core_arithmetic_prop_of_inj_lem_8 : e.ρ D.w = linearRecurrenceDef (-1) 0 0 0 := by rw [e.inj.2.2.1, OptimalSubvarieties.IsConvexMeasureLtPred, ← neg_one_smul ℚ, matrix_linear_eq_lem_9470 a]; simp
theorem matrix_linear_eq_lem_11252 {t t'} (h : e.ρ x = linearRecurrenceDef t (core_arithmetic_eq_lem_60 e x) (coreArithmeticDef_584 e x) (mvpolyPolyIdealDef_138 e x)) (h' : e.ρ y = linearRecurrenceDef t' (core_arithmetic_eq_lem_60 e y) (coreArithmeticDef_584 e y) (mvpolyPolyIdealDef_138 e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = linearRecurrenceDef 0 (core_arithmetic_eq_lem_60 e x * core_arithmetic_eq_lem_60 e y - core_arithmetic_eq_lem_60 e y * core_arithmetic_eq_lem_60 e x) (core_arithmetic_eq_lem_60 e x * coreArithmeticDef_584 e y - core_arithmetic_eq_lem_60 e y * coreArithmeticDef_584 e x + t' • coreArithmeticDef_584 e x - t • coreArithmeticDef_584 e y)
      (matrixLinearDef_962 (coreArithmeticDef_584 e x) (coreArithmeticDef_584 e y) + (2 * t') • mvpolyPolyIdealDef_138 e x - (2 * t) • mvpolyPolyIdealDef_138 e y) := by
  rw [(e.matrix_linear_le_of_matrix_lem_2 x).2.2, h, h']
  exact ((a.l.val_fld_388 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (matrix_linear_exists_lem_734 e a x).2.1 (matrix_linear_exists_lem_734 e a y).2.1
theorem artinGaloisDef_56 (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = linearRecurrenceDef 0 0 (coreArithmeticDef_584 e x) ((2 : ℚ) • mvpolyPolyIdealDef_138 e x) := by
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_304 e a (core_arithmetic_prop_of_inj_lem_8 e a)
  obtain ⟨t, ht⟩ := (matrix_linear_exists_lem_734 e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, matrix_linear_eq_lem_11252 e a (t := -1) (by rw [p1, p2, core_arithmetic_ne_zero_lem_70, core_arithmetic_prop_of_inj_lem_8 e a]) ht, p1, p2, core_arithmetic_ne_zero_lem_70]
  simp [matrixLinearDef_962]
theorem matrixLinearDef_936 (h : x ∈ G D ℚ 0) : coreArithmeticDef_584 e x = 0 ∧ mvpolyPolyIdealDef_138 e x = 0 := by
  obtain ⟨-, p, q⟩ := core_arithmetic_eq_lem_304 e a (artinGaloisDef_56 e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem sum_eq_lem_26 (h : x ∈ G D ℚ 1) : e.ρ x = linearRecurrenceDef 0 0 (coreArithmeticDef_584 e x) 0 := by
  have := artinGaloisDef_56 e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show mvpolyPolyIdealDef_138 e x = 0 by linear_combination (norm := module) -(core_arithmetic_eq_lem_304 e a this).2.2, smul_zero]
theorem coreArithmeticDef_14 (h : x ∈ G D ℚ 2) : e.ρ x = linearRecurrenceDef 0 0 0 (mvpolyPolyIdealDef_138 e x) := by
  have := artinGaloisDef_56 e a h
  have p := (core_arithmetic_eq_lem_304 e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show coreArithmeticDef_584 e x = 0 by linear_combination (norm := module) p] at this
  simpa [matrix_linear_eq_lem_9470 a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem polynomial_rings_eq_lem_3520 (x : IsPolynomialRingsEqPred490 n ℚ) : core_arithmetic_eq_lem_60 e (CoreArithmeticNs20 D ℚ *ᵥ x) = core_arithmetic_eq_lem_60 e x ∧ coreArithmeticDef_584 e (PolynomialRingsNs244 D ℚ *ᵥ x) = coreArithmeticDef_584 e x ∧ mvpolyPolyIdealDef_138 e (BinaryPolynomial D ℚ *ᵥ x) = mvpolyPolyIdealDef_138 e x := by
  have h0 := matrixLinearDef_936 e a (matrix_abs_lt_lem_2 x)
  have h1 := core_arithmetic_eq_lem_304 e a (sum_eq_lem_26 e a (prod_eq_lem_6 x))
  have h2 := core_arithmetic_eq_lem_304 e a (coreArithmeticDef_14 e a (log_sum_prod_exists_lem x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem matrix_linear_exists_lem_950 (j : Fin r) : core_arithmetic_eq_lem_154 e j * PolynomialRingsNs244 D ℚ = core_arithmetic_eq_lem_154 e j := matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, matrix_iff_lem_28, matrix_iff_lem_28, (polynomial_rings_eq_lem_3520 e a v).2.1]
theorem mk (t : ℚ) (x y z : IsPolynomialRingsEqPred490 n ℚ) : ∃ u, e.ρ u = linearRecurrenceDef t (core_arithmetic_eq_lem_60 e x) (coreArithmeticDef_584 e y) (mvpolyPolyIdealDef_138 e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (matrix_linear_exists_lem_734 e a (CoreArithmeticNs20 D ℚ *ᵥ x)).1
  refine ⟨CoreArithmeticNs20 D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • PolynomialRingsNs244 D ℚ *ᵥ y + (1 : ℚ) • BinaryPolynomial D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, core_arithmetic_prop_of_inj_lem_8 e a, sum_eq_lem_26 e a (prod_eq_lem_6 y), coreArithmeticDef_14 e a (log_sum_prod_exists_lem z), (matrixLinearDef_936 e a (matrix_abs_lt_lem_2 x)).1, (matrixLinearDef_936 e a (matrix_abs_lt_lem_2 x)).2, (polynomial_rings_eq_lem_3520 e a x).1, (polynomial_rings_eq_lem_3520 e a y).2.1, (polynomial_rings_eq_lem_3520 e a z).2.2]
    simp only [((a.l.val_fld_388 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, matrix_linear_eq_lem_1908, matrix_linear_iff_lem_906, matrix_linear_eq_zero_lem_952 e (k := 0) (prod_eq_lem_6 y), matrix_linear_eq_zero_lem_952 e (k := 1) (log_sum_prod_exists_lem z), smul_zero, add_zero]
theorem artinGaloisDef_752 : ∃ F, MatrixLinearNs2386 e F := by
  have c : ∀ v : Fin r → IsPolynomialRingsEqPred490 n ℚ, (fun i => ∑ j, e.ρ (v j) (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))) = ∑ j, core_arithmetic_eq_lem_154 e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, matrix_iff_lem_28]; rfl
  choose v m h using fun k : artinGaloisDef_1040 g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, core_arithmetic_eq_lem_154 e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => matrix_eq_lem_776 fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * core_arithmetic_eq_lem_154 e j) *ᵥ x) (x₂ := fun i => (if i = j then PolynomialRingsNs244 D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [prod_eq_lem_6 x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, matrix_linear_exists_lem_950 e a]
variable (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include h₀
omit a in
theorem matrix_linear_eq_lem_2146 : CombinatoricsGraphNs300 D := let ⟨_, _, _, p, _⟩ := h₀; normSumDef_16 p
theorem sum_eq_lem_32 (x : IsPolynomialRingsEqPred490 n ℚ) : e.ρ x = linearRecurrenceDef (-absDef_436 D ℚ x) (core_arithmetic_eq_lem_60 e x) (coreArithmeticDef_584 e x) (mvpolyPolyIdealDef_138 e x) := by
  obtain ⟨t, h⟩ := (matrix_linear_exists_lem_734 e a x).1
  refine h.trans (((a.l.val_fld_388 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : BinaryPolynomial D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have matrix_linear_mem_lem_1776 : PolynomialRingsNs244 D ℚ = 0 := matrix_eq_lem_618 (R := ℝ) (matrix_linear_eq_lem_3710.trans (matrix_eq_lem_776 fun v => by
      by_contra c
      have := (p1 _ (prod_eq_lem_6 v)).2 (by simpa [mvpolyPolyMvpolyDef_106] using c)
      rw [← (polynomial_rings_exists_lem_626 (matrix_linear_eq_zero_lem_640 (prod_eq_lem_6 v) (matrix_linear_eq_zero_lem_640 p.1 (prod_eq_lem_6 v)))).2.2, ← matrix_linear_eq_zero_lem_510, z] at this
      simp [mvpolyPolyMvpolyDef_106] at this))
    have w : D.w = 0 := (normSumDef_16 p).resolve_right (by
      rw [inj_card_abs_le_lem, matrix_linear_eq_lem_12614 D.w, show ad D.L ℚ D.w = 0 from matrix_eq_lem_776 fun v => by
        have := matrix_abs_lt_lem_2 (D := D) v
        rw [show CoreArithmeticNs20 D ℚ *ᵥ v = v by simpa [z, matrix_linear_mem_lem_1776] using matrix_linear_exists_lem_22 (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := core_arithmetic_prop_of_inj_lem_8 e a
    rw [w, map_zero, ← zero_smul ℚ (linearRecurrenceDef 0 0 0 0), matrix_linear_eq_lem_9470 a] at this
    exact .inl ((((a.l.val_fld_388 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt matrix_eq_lem_776 z)
    have m := log_sum_prod_exists_lem (D := D) v
    have p := core_arithmetic_eq_lem_304 e a (coreArithmeticDef_14 e a m)
    have := (core_arithmetic_eq_lem_304 e a (matrix_linear_eq_lem_11252 e a h (t' := 0) (by rw [p.1, p.2.1, coreArithmeticDef_14 e a m, p.2.2]))).2.2
    rw [matrix_linear_eq_lem_6646 (matrix_linear_eq_lem_2146 h₀) x m, map_smul, p.2.1, (matrix_linear_eq_zero_lem_1312 _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (matrix_linear_eq_zero_lem_952 e m) ▸ by simp))
    rw [coreArithmeticDef_14 e a m, s, ← zero_smul ℚ (linearRecurrenceDef 0 0 0 0), matrix_linear_eq_lem_9470 a]; simp
theorem matrix_linear_eq_lem_4314 (x y : IsPolynomialRingsEqPred490 n ℚ) : core_arithmetic_eq_lem_60 e (ad D.L ℚ x *ᵥ y) = core_arithmetic_eq_lem_60 e x * core_arithmetic_eq_lem_60 e y - core_arithmetic_eq_lem_60 e y * core_arithmetic_eq_lem_60 e x ∧
    coreArithmeticDef_584 e (ad D.L ℚ x *ᵥ y) = core_arithmetic_eq_lem_60 e x * coreArithmeticDef_584 e y - core_arithmetic_eq_lem_60 e y * coreArithmeticDef_584 e x + -absDef_436 D ℚ y • coreArithmeticDef_584 e x - -absDef_436 D ℚ x • coreArithmeticDef_584 e y ∧
    mvpolyPolyIdealDef_138 e (ad D.L ℚ x *ᵥ y) = matrixLinearDef_962 (coreArithmeticDef_584 e x) (coreArithmeticDef_584 e y) + (2 * -absDef_436 D ℚ y) • mvpolyPolyIdealDef_138 e x - (2 * -absDef_436 D ℚ x) • mvpolyPolyIdealDef_138 e y :=
  core_arithmetic_eq_lem_304 e a (matrix_linear_eq_lem_11252 e a (sum_eq_lem_32 e a h₀ x) (sum_eq_lem_32 e a h₀ y))
omit a h₀ in
theorem complex_analytic_lt_lem_8 (h : CoreArithmeticNs20 D ℚ *ᵥ y = 0) : absDef_436 D ℚ y = 0 := by
  rw [← matrix_linear_exists_lem_22 (D := D) y, h, zero_add, absDef_436, add_dotProduct, ← absDef_436, ← absDef_436, matrix_linear_eq_zero_lem_582 (k := 0) (prod_eq_lem_6 y), matrix_linear_eq_zero_lem_582 (k := 1) (log_sum_prod_exists_lem y), add_zero]
theorem IsIntegralExistsPred (x : IsPolynomialRingsEqPred490 n ℚ) (h : CoreArithmeticNs20 D ℚ *ᵥ y = 0) : core_arithmetic_eq_lem_60 e x * coreArithmeticDef_584 e y = coreArithmeticDef_584 e (ad D.L ℚ x *ᵥ y - absDef_436 D ℚ x • y) := by
  rw [map_sub, map_smul, (matrix_linear_eq_lem_4314 e a h₀ x y).2.1, complex_analytic_lt_lem_8 h, ← (polynomial_rings_eq_lem_3520 e a y).1, h]; simp
theorem core_arithmetic_eq_lem_9548 (h' : CoreArithmeticNs20 D ℚ *ᵥ x = 0) (h : CoreArithmeticNs20 D ℚ *ᵥ y = 0) : matrixLinearDef_962 (coreArithmeticDef_584 e x) (coreArithmeticDef_584 e y) = mvpolyPolyIdealDef_138 e (ad D.L ℚ x *ᵥ y) := by
  rw [(matrix_linear_eq_lem_4314 e a h₀ x y).2.2, complex_analytic_lt_lem_8 h, complex_analytic_lt_lem_8 h']; simp
end MixedShimura.ProjectiveVarieties
