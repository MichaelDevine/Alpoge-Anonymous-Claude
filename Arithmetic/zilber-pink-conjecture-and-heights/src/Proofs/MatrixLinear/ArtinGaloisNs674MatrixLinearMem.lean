import Proofs.MatrixLinear.MixedShimuraCoreArithmetic830
import Proofs.MatrixLinear.MatrixLinearNs2142MatrixLinearExists
import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962
import Proofs.MatrixLinear.ArtinGaloisNs2432MatrixEq776

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ArtinGaloisNs674
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.L MixedShimura.MatrixLinearNs2142 CoreArithmeticNs3622 OptimalSubvarieties.LT.CoreArithmeticNs2556
open MatrixLinearNs806.MatrixLinearNs1610 (tendstoDef_18 core_arithmetic_eq_lem_11070 core_arithmetic_eq_lem_16358 core_arithmetic_eq_lem_16482 core_arithmetic_iff_lem_662 core_arithmetic_eq_zero_lem_992 inj_lt_lem_12)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14)
open OptimalSubvarieties (linearRecurrenceDef artin_galois_mem_lem_1100 IsTensorLiouvilleExistsPred10 matrixLinearDef_806 zmodDef_96)
open OptimalSubvarieties.ArtinGaloisNs2432 (matrix_abs_lt_lem_58 matrix_abs_lt_lem_12 matrix_abs_eq_zero_lem_8 matrix_linear_iff_lem_270 matrix_linear_iff_lem_36 matrix_linear_eq_lem_8598)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_mem_lem_2396 {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem matrix_linear_mem_of_submodule_lem_186 {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := matrix_linear_mem_of_submodule_lem_112 (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => matrix_linear_mem_lem_2396 (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => matrix_linear_mem_lem_2396 (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (matrix_linear_mem_lem_2396 (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (matrix_linear_mem_lem_2396 (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ ν : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
  {P : Matrix (Fin B.CoreArithmeticNs3580.n) (Fin n) ℚ} {E₂ : PolynomialRingsNs280} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def ArtinGaloisNs3170 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] AbelianHeightsNs14 ((g + g) + (r + r)) ℚ where
  toFun x := matrixLinearDef_806 (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [matrix_abs_lt_lem_58, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [matrix_abs_eq_zero_lem_8, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def matrixLinearDef_710 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] IsPolynomialRingsEqPred490 E₂.n ℚ where
  toFun x := tendstoDef_18 e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [core_arithmetic_eq_lem_11070, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [core_arithmetic_eq_lem_16358, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev polynomial_rings_eq_lem_4406 (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem matrix_linear_eq_lem_8882 (x y : Fin n ⊕ Fin n → ℚ) : ArtinGaloisNs3170 e (polynomial_rings_eq_lem_4406 D x y) = ⁅ArtinGaloisNs3170 e x, ArtinGaloisNs3170 e y⁆ :=
  (congrArg₂ matrixLinearDef_806 ((e.matrix_linear_le_of_matrix_lem_2 _).2.2 _) ((e.matrix_linear_le_of_matrix_lem_2 _).2.2 _)).trans (by rw [← matrix_abs_lt_lem_12, ← core_arithmetic_eq_lem_15854, ← core_arithmetic_eq_lem_15854]; rfl)

variable (a : CoreArithmeticStruct268)
include a
theorem matrix_linear_exists_lem_926 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = linearRecurrenceDef (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← matrix_linear_eq_zero_lem_1356, mulVec_smul, mul_smul, show I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ μ = _ from linear_recurrence_eq_lem_486.symm]
    exact funext fun i => by simp [φ, mvpoly_poly_eq_lem_10]
  · rw [← matrix_eq_lem_1026, map_smul, show (2 * I) • artinGaloisDef_132 e.ρ μ = _ from linear_recurrence_eq_lem_500.symm, (a.l.val_fld_5166 g r _ k.1).2.2.1, matrix_linear_eq_lem_7546]
    refine ⟨_, _, congrFun₂ (congrArg₂ linearRecurrenceDef ?_ (Matrix.ext fun i j => by simp [φ, OptimalSubvarieties.matrixMatrixDef_14])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem prod_mem_of_submodule_lem_12 {w d x y z : IsPolynomialRingsEqPred490 n ℚ} {c : ℚ} (complexAnalyticDef_38 : e.α *ᵥ w = 0) (complexAnalyticDef_128 : ∃ v S, e.ρ w = linearRecurrenceDef (-1) 0 v S) (q : ∃ v S, e.ρ d = linearRecurrenceDef c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, complexAnalyticDef_128⟩ := complexAnalyticDef_128
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.val_fld_388 g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = linearRecurrenceDef 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = linearRecurrenceDef 0 0 (v + t • v) (S + t • (OptimalSubvarieties.matrixLinearDef_962 v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.matrix_linear_le_of_matrix_lem_2 w).2.2, q, complexAnalyticDef_128, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [MatrixLinearNs2372.PolynomialRingsNs660]) (by simp [MatrixLinearNs2372.PolynomialRingsNs660]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, complexAnalyticDef_128, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, matrix_linear_eq_zero_lem_596, complexAnalyticDef_38, sum_eq_zero_lem_176, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show OptimalSubvarieties.matrixLinearDef_962 v₀ 0 = 0 by simp [OptimalSubvarieties.matrixLinearDef_962], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem matrix_linear_eq_lem_5548 (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ OptimalSubvarieties.absDef_574 g r) {A} (u : A ∈ OptimalSubvarieties.subsetEqualIndicator g 𝔲) :
    ∃ Z ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (OptimalSubvarieties.matrixLinearDef_1292 Z - OptimalSubvarieties.matrixLinearDef_1292 T).map φ = A := by
  have M := a.l.val_fld_388 g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, -⟩ := (a.l.val_fld_1226 g r).2.1 _ h.2 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) (OptimalSubvarieties.matrixLinearDef_1370 T + mvpolyPolyMvpolyDef_106 ℂ S)
    (((a.l.val_fld_1226 g r).1 T h).2.1.add ((IsMatrixSumEqPred2 S s).map _))
  generalize OptimalSubvarieties.IsConvexMeasureExistsPred2 _ _ _ = Z at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 polynomialRingsDef_754
  replace matrix_linear_ne_zero_lem_38 : OptimalSubvarieties.tau_2 Z = OptimalSubvarieties.tau_2 T := matrix_linear_ne_zero_lem_38
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (OptimalSubvarieties.matrixLinearDef_1292 Z - OptimalSubvarieties.matrixLinearDef_1292 T).map φ = linearRecurrenceDef 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.val_fld_5166 g r _ matrix_linear_mem_lem_1776).2.2.1, (a.l.val_fld_5166 g r _ h).2.2.1, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, sub_eq_add_neg (linearRecurrenceDef _ _ _ _), ← neg_one_smul ℂ (linearRecurrenceDef _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, matrix_linear_eq_lem_7546, ← matrix_linear_eq_of_matrix_lem_24]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨matrix_linear_mem_lem_1776, OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem abelian_heights_lt_lem_46 {T T' Z Z' : ArtinGaloisNs1088 (g + r)} (h : zmodDef_96 T T' ∈ OptimalSubvarieties.absDef_574 _ _) (h' : zmodDef_96 Z Z' ∈ OptimalSubvarieties.absDef_574 _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 Z Z') - OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 T T')).map φ = matrixLinearDef_806 ((OptimalSubvarieties.matrixLinearDef_1292 Z - OptimalSubvarieties.matrixLinearDef_1292 T).map φ) ((OptimalSubvarieties.matrixLinearDef_1292 Z' - OptimalSubvarieties.matrixLinearDef_1292 T').map φ) := by
  rw [core_arithmetic_eq_lem_20520 a.l.val_fld_5166 _ _ h, core_arithmetic_eq_lem_20520 a.l.val_fld_5166 _ _ h', matrix_abs_lt_lem_12, core_arithmetic_eq_lem_9640 _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = artin_galois_mem_lem_1100 (e.ρ x))
include p
theorem core_arithmetic_exists_of_log_surj_lem {x y t w : IsPolynomialRingsEqPred490 n ℚ} {c : ℚ} (complexAnalyticDef_38 : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = linearRecurrenceDef (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ OptimalSubvarieties.low ℚ g j = c • OptimalSubvarieties.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (abs_iff_lem_96 e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [matrix_linear_eq_of_matrix_lem_182, mulVec_sub, sub_eq_zero] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.val_fld_388 g r).2.1 ℚ _ (-c)).1 ⟨(e.matrix_linear_le_of_matrix_lem_2 (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (matrix_linear_eq_lem_12902 a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, linear_recurrence_eq_lem_486, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := prod_mem_of_submodule_lem_12 e a complexAnalyticDef_38.1 complexAnalyticDef_38.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, linear_recurrence_eq_lem_500, sub_sub_cancel, sub_self]))
variable (q : MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂)
include q
theorem matrix_linear_eq_lem_3202 (x y : Fin n ⊕ Fin n → ℚ) : matrixLinearDef_710 e P e₂ (polynomial_rings_eq_lem_4406 D x y) = ad E₂.L ℚ (matrixLinearDef_710 e P e₂ x) *ᵥ matrixLinearDef_710 e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, matrix_linear_eq_lem_5920 e a p, mulVec_mulVec]
  (congrArg₂ (tendstoDef_18 e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (inj_lt_lem_12 _ _ (_, _))).symm
theorem IsCoreArithmeticEqPred2 {𝔥} {G : MatrixLinearNs1520 E₂.n} (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (m' : ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : CoreArithmeticNs6 B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, ArtinGaloisNs3170 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ matrixLinearDef_710 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_mem_lem_918 e a p m
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := matrix_linear_mem_lem_918 e a p m'
  have b := ((a.l.val_fld_366 g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 (e.σ μ).1 (e.σ ν).1) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, ArtinGaloisNs3170 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [core_arithmetic_eq_lem_20520 a.l.val_fld_5166 _ _ b, linear_recurrence_eq_lem_486, l1, ← matrix_abs_eq_zero_lem_8, Submodule.smul_mem_iff _ (by simp)]
    exact OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.trans (forall_congr' fun φ => by rw [core_arithmetic_eq_lem_9640 _ φ.map_zero, matrix_eq_lem_1026, matrix_eq_lem_1026]; rfl)
  have h2 : MatrixLinearNs806.card_abs_prod_le_lem e₂ (B.IsMatrixLinearLePred (e.σ μ)) (B.IsMatrixLinearLePred (e.σ ν)) ∈ matrixLinearDef_666 G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, matrixLinearDef_710 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.artin_galois_iff_lem_40, show mvpoly_poly_eq_lem_10 (MatrixLinearNs806.card_abs_prod_le_lem e₂ _ _) = tendstoDef_18 e₂ (mvpoly_poly_eq_lem_10 _) (mvpoly_poly_eq_lem_10 _) from core_arithmetic_eq_lem_16482 _ _ ofReal, linear_recurrence_eq_lem_500, sqrtNormIntegralDef, ← core_arithmetic_eq_lem_16358,
      Submodule.smul_mem_iff _ I_ne_zero, convex_measure_iff_lem_52]
    exact forall_congr' fun φ => by rw [show φ ∘ tendstoDef_18 e₂ _ _ = tendstoDef_18 e₂ (φ ∘ _) (φ ∘ _) from core_arithmetic_eq_lem_16482 _ _ φ, matrix_linear_eq_zero_lem_1356, matrix_linear_eq_zero_lem_1356]; rfl
  have x : ∀ z ∈ B.X r, B.IsMatrixLinearLePred z ∈ B.E.X := fun z k => (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem mvpoly_poly_eq_lem {G} (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (t : coreArithmeticDef_830 D G) (ne : (convex_measure_eq_lem_120 D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, IsSaturated 𝔲 𝔥 ∧ {z | CoreArithmeticNs6 B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' convex_measure_eq_lem_120 D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 (g + g) (r + r)).2.1
  have M := (a.l.val_fld_366 g r g r).1
  let 𝔨 : MatrixLinearNs2372.Lie ((g + g) + (r + r)) := { G.map (ArtinGaloisNs3170 e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, matrix_linear_eq_lem_8882 e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, IsTensorLiouvilleExistsPred10 A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, ArtinGaloisNs3170 e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (matrix_linear_mem_lem_918 e a p m).1
    have l := (matrix_linear_mem_lem_918 e a p m').1
    exact (((IsCoreArithmeticEqPred2 e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (ArtinGaloisNs3170 e)).map (matrixLinearDef_710 e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.2 fun φ =>
      ⟨?_, OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.IsMatrixSumEqPred2.2 _).1 (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.IsMatrixSumEqPred2.2 _).1 (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [abelian_heights_lt_lem_46 a h.1 b, d, d']
    exact congrArg₂ matrixLinearDef_806 (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : MatrixLinearNs1520 n), ∀ y ∈ (⊤ : MatrixLinearNs1520 n), ad D.L ℚ x *ᵥ y ∈ (⊤ : MatrixLinearNs1520 n) := fun _ _ _ _ => trivial
    have m' : μ ∈ IsAbsExistsPred6 D μ₀ ⊤ := ⟨m, convex_measure_iff_lem_52.2 fun _ => trivial⟩
    have o := matrix_linear_eq_lem_4178 e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.2 fun φ => by
      obtain ⟨x, -, k⟩ := (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 h.1.2.2 φ).1
      rw [core_arithmetic_eq_lem_20520 a.l.val_fld_5166 _ _ h.1.1, core_arithmetic_eq_lem_9640 _ φ.map_zero] at k
      exact (matrix_linear_iff_lem_1090 e s).2 ⟨_, trivial, (matrix_linear_eq_lem_8598 k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, matrix_linear_iff_lem_1258.2 fun φ => by
      obtain ⟨x, -, k⟩ := matrix_linear_iff_lem_1258.1 h.2.2.2 φ
      exact (submodule_mem_lem_358 e p).ge ⟨_, trivial, ((core_arithmetic_iff_lem_662 ..).1 (k.trans (core_arithmetic_eq_lem_16482 _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, matrix_linear_mem_of_submodule_lem_186.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩, y, ⟨core_arithmetic_le_lem_1694, h_val_hyp_172⟩, y2⟩ := ((IsCoreArithmeticEqPred2 e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := matrix_linear_exists_lem_926 e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := matrix_linear_mem_of_submodule_lem_186.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (ArtinGaloisNs3170 e (x - y))).1 (by rw [map_sub, core_arithmetic_le_lem_5742]; exact sub_mem core_arithmetic_le_lem_5916 h_val_hyp_172)
    have g1 := add_mem (sub_mem x1 core_arithmetic_le_lem_1694) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine matrix_linear_mem_lem_2396 (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (core_arithmetic_exists_of_log_surj_lem e a p (k μ m) (matrix_linear_eq_lem_8598 core_arithmetic_le_lem_5742).1 ((core_arithmetic_iff_lem_662 ..).1 y2).1 ((matrix_linear_iff_lem_36 d).1 l).1 rfl rfl rfl) i
    · exact congrFun (core_arithmetic_exists_of_log_surj_lem e a p (k μ₁ b) (matrix_linear_eq_lem_8598 core_arithmetic_le_lem_5742).2 ((core_arithmetic_iff_lem_662 ..).1 y2).2 ((matrix_linear_iff_lem_36 d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (IsCoreArithmeticEqPred2 e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, matrix_linear_mem_of_submodule_lem_186.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨matrix_linear_mem_of_submodule_lem_186.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (matrix_linear_mem_lem_2396 (matrix_linear_eq_lem_8882 e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, matrix_linear_eq_lem_3202 e a p q x y⟩

theorem abs_le_of_sum_lem {𝔥} {G₂ : MatrixLinearNs1520 E₂.n} (s : IsSaturated 𝔲 𝔥) (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (m' : ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (h : CoreArithmeticNs6 B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, coreArithmeticDef_830 D G ∧ convex_measure_eq_lem_120 D μ₀ μ G = {μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | CoreArithmeticNs6 B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (ArtinGaloisNs3170 e) ⊓ G₂.comap (matrixLinearDef_710 e P e₂), ⟨fun x u y v => ⟨(matrix_linear_mem_lem_2396 (matrix_linear_eq_lem_8882 e x y) (𝔥.lie_mem u.1 v.1) :),
    (matrix_linear_mem_lem_2396 (matrix_linear_eq_lem_3202 e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      matrix_linear_mem_of_submodule_lem_186.trans ((IsCoreArithmeticEqPred2 e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.IsMatrixSumEqPred2.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.val_fld_388 g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (abs_iff_lem_96 e (R := ℚ)).2 ⟨B.sum_prod_eq_lem_184.1 (by rw [matrix_linear_eq_of_matrix_lem_182, p, z, matrix_linear_eq_lem_12902 a, map_zero]), matrix_linear_eq_zero_lem_1422 e (k := 1) (D.low b)⟩
  have k := (matrix_linear_mem_lem_918 e a p m).1.1
  have l := (matrix_linear_mem_lem_918 e a p m').1.1
  have o : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, T ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, matrix_linear_mem_lem_1776, φ, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_eq_lem_5548 a e.IsMatrixSumEqPred2.1 k c
  obtain ⟨Z', h_eq_hyp_8918, φ', h_step_hyp_1958⟩ := matrix_linear_eq_lem_5548 a e.IsMatrixSumEqPred2.1 l c
  have s1 := s _ _ h.1 _ matrix_linear_mem_lem_1776 _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ h_eq_hyp_8918
  have t1 := OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [abelian_heights_lt_lem_46 a h.1.1 s1.1, matrix_linear_ne_zero_lem_38, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [abelian_heights_lt_lem_46 a h.1.1 s2.1, h_step_hyp_1958, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (matrix_linear_mem_lem_2396 ((congrArg₂ (tendstoDef_18 e₂) h0 (mulVec_zero (H e P))).trans core_arithmetic_eq_zero_lem_992) G₂.zero_mem :)⟩,
    t2, (matrix_linear_mem_lem_2396 ((congrArg₂ (tendstoDef_18 e₂) (mulVec_zero (H e P)) h0).trans core_arithmetic_eq_zero_lem_992) G₂.zero_mem :)⟩

omit e p q in
theorem matrix_linear_eq_lem_3804 : IsAbsExistsPred20 := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := matrix_exists_lem_12 e a
  ⟨fun _ => mvpoly_poly_eq_lem e a p q m, fun _ _ s _ => abs_le_of_sum_lem e a p q s m⟩

end MixedShimura.ArtinGaloisNs674
