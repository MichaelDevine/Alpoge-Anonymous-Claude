import Proofs.MatrixLinear.ProjectiveVarietiesMatrixCardAbs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open MatrixLinearNs2372 (artinGaloisDef_1040 PolynomialRingsNs660 AbelianHeightsNs14 artinGaloisDef_132 combinatoricsGraphDef_32 IsMultiplicativeSpectrumPoint)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 core_arithmetic_eq_lem_17920 combinatorics_graph_eq_lem_20 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734 tau_2 matrixMatrixDef_14 MatrixLinearNs1276 IsMatrixLinearMemPred2)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)

theorem matrix_eq_lem_2276 {R : Type} [Field R] [CharZero R] (γ : matrixLinearDef_768 n) : mvpolyPolyMvpolyDef_106 R (submoduleDef_162 γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem core_arithmetic_eq_lem_376 (γ : matrixLinearDef_768 n) : submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 ∧ submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 := matrix_linear_eq_lem_8980 γ
theorem matrix_linear_eq_lem_1886 {G : ℕ} (β β' : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 (β * β').1 = combinatoricsGraphDef_32 β.1 * combinatoricsGraphDef_32 β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_linear_eq_lem_3598 {G : ℕ} : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_linear_eq_lem_11394 {G : ℕ} (β : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 β.1 * combinatoricsGraphDef_32 β⁻¹.1 = 1 ∧ combinatoricsGraphDef_32 β⁻¹.1 * combinatoricsGraphDef_32 β.1 = 1 := by
  rw [← matrix_linear_eq_lem_1886, ← matrix_linear_eq_lem_1886, mul_inv_cancel, inv_mul_cancel, matrix_linear_eq_lem_3598, and_self]
theorem matrix_linear_iff_lem_194 {L : MatrixMatrixSumStruct n} {G : CoreArithmeticNs1920 n ℚ} : MatrixLinearNs2814 L G ↔ MatrixLinearNs2814 L (mvpolyPolyMvpolyDef_106 ℝ G) :=
  ⟨fun h x => matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, S.submodule_mem_lem_92, S.submodule_mem_lem_92, matrix_linear_eq_zero_lem_1356, h], fun h x => matrix_eq_lem_618 (R := ℝ) (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, show mvpolyPolyMvpolyDef_106 ℝ (ad L ℚ x) = _ from matrix_sum_eq_lem_132 (Rat.castHom ℝ) x, show mvpolyPolyMvpolyDef_106 ℝ (ad L ℚ _) = _ from matrix_sum_eq_lem_132 (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = matrix_det_eq_lem_2 ℝ x from rfl, matrix_linear_eq_of_matrix_lem_546]; rfl)⟩
theorem matrix_linear_mem_lem_2736 {E : PolynomialRingsNs280} {δ : matrixLinearDef_768 E.n} (h : PureShimura.IsMatrixLinearEqPred634 E.L E.y₀ δ) : MatrixLinearNs2814 E.L (submoduleDef_162 δ) := matrix_linear_eq_lem_11240 h
theorem matrix_linear_mem_lem_2296 {R : Type} [Field R] [CharZero R] {s : IsPolynomialRingsEqPred490 n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (polynomial_rings_exists_lem_626 h).2.2, ← matrix_linear_eq_zero_lem_510, matrix_linear_eq_zero_lem_1356]; exact log_sum_prod_exists_lem _
theorem matrix_linear_iff_lem_192 {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (matrix_eq_zero_lem_294 fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem matrix_mem_of_det_val_lem {x : B.P r} : (μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ mvpoly_poly_eq_lem_10 x.2 = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ (I • μ) ∧ OptimalSubvarieties.matrixLinearDef_1292 x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem polynomial_rings_nonempty_lem (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : e.σ μ ∈ B.X r ∧ mvpoly_poly_eq_lem_10 (e.σ μ).2 = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ (I • μ) ∧ OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (matrix_mem_of_det_val_lem e).1 ⟨m, rfl⟩
theorem matrix_linear_eq_lem_12552 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (m' : μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := polynomial_rings_nonempty_lem e m
  obtain ⟨-, p', q'⟩ := polynomial_rings_nonempty_lem e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine matrix_linear_iff_lem_192 fun φ => inj e ?_ ?_
  · rw [← matrix_linear_eq_of_matrix_lem_386, ← matrix_linear_eq_of_matrix_lem_386, smul_right_injective _ (by simp) q]
  · rw [← matrix_linear_eq_zero_lem_1356, ← matrix_linear_eq_zero_lem_1356, smul_right_injective _ I_ne_zero p]
theorem submodule_eq_lem_280 : OptimalSubvarieties.core_arithmetic_le_lem (OptimalSubvarieties.subsetEqualIndicator g 𝔲) = (OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))).map (ex ℂ e.ρ) := by
  rw [OptimalSubvarieties.submoduleDef_192, Submodule.map_span, Set.image_image, OptimalSubvarieties.core_arithmetic_le_lem, show (OptimalSubvarieties.subsetEqualIndicator g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.IsMatrixSumEqPred2.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => matrix_eq_zero_lem_182 fun φ => ?_)
  rw [matrix_linear_eq_of_matrix_lem_386, ← one_smul ℂ (OptimalSubvarieties.toC _), show OptimalSubvarieties.toC (e.ρ x) = mvpolyPolyMvpolyDef_106 ℂ _ from rfl, matrix_linear_eq_of_matrix_lem_24, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem matrix_linear_exists_lem_330 {s} (h : s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact matrix_linear_mem_lem_1398 (Rat.castHom ℂ) (D.low m)) h
theorem polynomial_rings_le_lem_2 {s} (h : s ∈ G D ℂ 2) : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ s = 0 := matrix_eq_zero_lem_294 fun φ => by rw [matrix_linear_eq_zero_lem_1356, matrix_linear_eq_zero_lem_952 e (matrix_linear_mem_lem_2296 h φ)]
def IsCardProdExistsPred12 (μ : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℝ := fun i => (2 * I * μ i).re
theorem sumDef_444 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : mvpolyPolyMvpolyDef_106 ℝ e.α *ᵥ IsCardProdExistsPred12 μ = (2 : ℝ) • (e.σ μ).2 := matrix_linear_iff_lem_192 fun φ => by
  have := matrix_linear_eq_zero_lem_1356 (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [matrix_linear_eq_zero_lem_1356]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (polynomial_rings_nonempty_lem e m).2.1]
  exact funext fun i => by simp [mvpoly_poly_eq_lem_10]

def MatrixLinearNs100 (β : AbelianHeightsNs14 (g + r) ℚ) (δ : CoreArithmeticNs1920 B.D.n ℚ) (γ : CoreArithmeticNs1920 n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem PrimeStruct136 : MatrixLinearNs100 e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : AbelianHeightsNs14 (g + r) ℚ} {δ δ' : CoreArithmeticNs1920 B.D.n ℚ} {γ γ' : CoreArithmeticNs1920 n ℚ}
theorem MatrixLinearNs100.mvpoly_poly_eq_lem (h : MatrixLinearNs100 e 1 1 γ) : γ = 1 := matrix_eq_lem_776 fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : MatrixLinearNs100 e β δ γ)
include h
theorem MatrixLinearNs100.polynomial_rings_exists_lem_10 (x : IsPolynomialRingsEqPred490 n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem MatrixLinearNs100.mul (h' : MatrixLinearNs100 e β' δ' γ') : MatrixLinearNs100 e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem MatrixLinearNs100.core_arithmetic_eq_lem_90 (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : MatrixLinearNs100 e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem MatrixLinearNs100.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.polynomial_rings_exists_lem_10, q])
theorem MatrixLinearNs100.artinGaloisDef_8 (i : β * β' = 1) (j : MatrixLinearNs2814 B.D.L δ) : MatrixLinearNs2814 D.L γ := fun x => matrix_eq_lem_776 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [matrix_linear_exists_lem_424, matrix_linear_exists_lem_424, h.polynomial_rings_exists_lem_10, h.polynomial_rings_exists_lem_10, j.matrix_linear_le_of_matrix_lem_2])
  simp only [(e.matrix_linear_le_of_matrix_lem_2 _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : CoreArithmeticStruct268)
include a
theorem val_lt_lem_128 {γ₀ : AbelianHeightsNs14 g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : MatrixLinearNs2262 g r ℚ) (c t) {A} (v S) (h : PolynomialRingsNs660 A) :
    combinatorics_graph_eq_lem_20 γ₀ b c * linearRecurrenceDef t A v S = linearRecurrenceDef t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + matrixLinearDef_962 b (γ₀ * v) - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * combinatorics_graph_eq_lem_20 γ₀ b c :=
  (((a.l.val_fld_346 g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : IsMultiplicativeSpectrumPoint (g + r)} {δ : matrixLinearDef_768 B.D.n} (p : MatrixLinearNs1276 β) (q : PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ)
include p
theorem matrix_linear_mem_lem_1110 {T} (m : T ∈ OptimalSubvarieties.absDef_574 g r) : MatrixLinearNs2372.arithmeticAction β.1 T ∈ OptimalSubvarieties.absDef_574 g r ∧ OptimalSubvarieties.matrixLinearDef_1292 (MatrixLinearNs2372.arithmeticAction β.1 T) * mvpolyPolyMvpolyDef_106 ℂ (combinatoricsGraphDef_32 β.1) = mvpolyPolyMvpolyDef_106 ℂ (combinatoricsGraphDef_32 β.1) * OptimalSubvarieties.matrixLinearDef_1292 T := by
  obtain ⟨u, v, -⟩ := (a.l.val_fld_5166 g r T m).2.2.2 _ ((a.l.val_fld_346 g r).2.2.1 β p).1
  rw [(a.G.f.val_fld_4024 _).1, v, mul_assoc, show (OptimalSubvarieties.toC _)⁻¹ * mvpolyPolyMvpolyDef_106 ℂ (combinatoricsGraphDef_32 β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := mvpolyPolyMvpolyDef_106 ℂ (combinatoricsGraphDef_32 β⁻¹.1)) ((matrix_eq_lem_2100 _ _).symm.trans (by rw [(matrix_linear_eq_lem_11394 β).1, matrix_eq_lem_1778]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem MatrixLinearNs100.polynomial_rings_eq_lem_5700 {γ} (h : MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) γ) (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    mvpolyPolyMvpolyDef_106 ℂ γ *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ (MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1, arithmeticAction δ (e.σ μ).2) = e.σ (mvpolyPolyMvpolyDef_106 ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := polynomial_rings_nonempty_lem e m
  obtain ⟨y, z⟩ := matrix_linear_mem_lem_1110 a p x.1
  refine (matrix_mem_of_det_val_lem e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← matrix_eq_lem_2100, h.1, matrix_eq_lem_2100, ← mulVec_mulVec, ← u, arithmeticAction, matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_2276, ← matrix_eq_lem_1014 ofRealHom]; rfl
  · rw [← mul_one (OptimalSubvarieties.matrixLinearDef_1292 _), ← mul_one (ex _ _ _), ← matrix_eq_lem_1778, ← (matrix_linear_eq_lem_11394 β).1, matrix_eq_lem_2100, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, matrix_linear_eq_of_matrix_lem_386, matrix_linear_eq_of_matrix_lem_386, matrix_linear_eq_zero_lem_1356, h.2])
theorem MatrixLinearNs100.polynomial_rings_eq_lem_90 {γ : matrixLinearDef_768 n} (h : MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)) (p' : MatrixLinearNs1276 β⁻¹) (q' : PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ⁻¹) :
    IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast) := by
  rw [← matrix_eq_lem_2276]
  refine ⟨(isUnit_det_of_right_inverse (B := mvpolyPolyMvpolyDef_106 ℝ (submoduleDef_162 γ⁻¹)) (by rw [← matrix_eq_lem_2100, (core_arithmetic_eq_lem_376 γ).1, matrix_eq_lem_1778])).ne_zero,
    matrix_linear_iff_lem_194.1 (h.artinGaloisDef_8 (matrix_linear_eq_lem_11394 β).1 (matrix_linear_mem_lem_2736 q)), fun s m => matrix_linear_iff_lem_192 fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.val_fld_346 g r).1 ℚ).1 _).1 ((a.l.val_fld_346 g r).2.2.1 β p).1
    have m := matrix_linear_mem_lem_2296 m φ
    rw [matrix_linear_eq_zero_lem_1356]
    refine h.ext (matrix_linear_eq_lem_11394 β).1 ?_ (by rw [matrix_linear_eq_zero_lem_952 e m, mulVec_zero])
    rw [coreArithmeticDef_14 e a m, v, val_lt_lem_128 a u _ _ _ _ _ (by simp [PolynomialRingsNs660])]; simp [matrixLinearDef_962]
  · rw [show (mvpolyPolyMvpolyDef_106 ℝ (submoduleDef_162 γ)).map ofReal = _ from matrix_eq_lem_1014 ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.polynomial_rings_eq_lem_5700 a p q m).1) fun μ m =>
      ⟨_, ((h.core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_11394 β).2 (core_arithmetic_eq_lem_376 δ).2 (core_arithmetic_eq_lem_376 γ).1).polynomial_rings_eq_lem_5700 a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← matrix_eq_lem_2100, (core_arithmetic_eq_lem_376 γ).1, matrix_eq_lem_1778, one_mulVec]
end
variable (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
include m
theorem matrix_linear_eq_lem_6320 (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    linearRecurrenceDef (φ I) ((matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (e.σ μ).1))).map φ) (coreArithmeticDef_584 e (φ ∘ ((2 * I) • μ))) (mvpolyPolyIdealDef_138 e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := polynomial_rings_nonempty_lem e m
  obtain ⟨t, h⟩ := (matrix_linear_exists_lem_734 e a (φ ∘ ((2 * I) • μ))).1
  have k := matrix_linear_eq_of_matrix_lem_386 e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.val_fld_5166 g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.val_fld_388 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (matrix_linear_eq_lem_9940 g r (.inr (.inr ⟨0, o⟩)))) (matrix_linear_eq_lem_9940 g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, matrix_linear_eq_lem_10462, matrix_linear_eq_lem_10462, eq_comm] at this
  · exact (congrArg OptimalSubvarieties.artin_galois_mem_lem_1100 k).symm.trans (congrArg (Matrix.map · φ) ((a.l.val_fld_388 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem matrix_exists_lem_46 (φ : ℝ →ₗ[ℚ] ℚ) : (artinGaloisDef_132 (tau_2 (e.σ μ).1)).map φ = core_arithmetic_eq_lem_60 e (φ ∘ IsCardProdExistsPred12 μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (core_arithmetic_eq_lem_304 e a (matrix_linear_eq_lem_6320 e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem matrix_eq_lem_888 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = linearRecurrenceDef 1 0 (coreArithmeticDef_584 e x) (mvpolyPolyIdealDef_138 e x) ∧ CoreArithmeticNs20 D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := matrix_linear_eq_lem_6320 e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (matrixMatrixDef_14 _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show CoreArithmeticNs20 D ℚ *ᵥ x = x + (-1 : ℚ) • PolynomialRingsNs244 D ℚ *ᵥ x + (-1 : ℚ) • BinaryPolynomial D ℚ *ᵥ x by linear_combination (norm := module) matrix_linear_exists_lem_22 (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, sum_eq_lem_26 e a (prod_eq_lem_6 x), coreArithmeticDef_14 e a (log_sum_prod_exists_lem x), (polynomial_rings_eq_lem_3520 e a x).2.1, (polynomial_rings_eq_lem_3520 e a x).2.2]
    simp only [((a.l.val_fld_388 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [OptimalSubvarieties.IsConvexMeasureLtPred]
  · rw [matrix_linear_eq_lem_1908, mulVec_neg, matrix_linear_iff_lem_906, hx, ← matrix_linear_eq_zero_lem_1356, mul_smul, mulVec_smul, ← (polynomial_rings_nonempty_lem e m).2.1]
    exact funext fun i => by simp [mvpoly_poly_eq_lem_10]
include e in
theorem matrix_linear_eq_zero_lem_320 (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, matrix_eq_lem_1910, matrix_linear_eq_lem_6646 (matrix_linear_eq_lem_2146 h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from matrix_eq_zero_lem_294 fun φ => inj e (by
      rw [coreArithmeticDef_14 e a (matrix_linear_mem_lem_2296 h φ), coreArithmeticDef_14 e a (G D ℚ 2).zero_mem, Subsingleton.elim (mvpolyPolyIdealDef_138 e _) (mvpolyPolyIdealDef_138 e 0)]) (by rw [matrix_linear_eq_zero_lem_952 e (matrix_linear_mem_lem_2296 h φ), mulVec_zero])]
    simp
  · have : absDef_436 D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.val_fld_388 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((sum_eq_lem_32 e a h₀ _).symm.trans (matrix_linear_eq_lem_6320 e a m φ))).1.resolve_left o, absDef_436, matrix_linear_eq_lem_10848]
      exact add_neg_cancel _
    rw [absDef_436, smul_dotProduct, ← absDef_436, smul_eq_mul] at this
    rw [show 2 * absDef_436 D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end MixedShimura.ProjectiveVarieties
