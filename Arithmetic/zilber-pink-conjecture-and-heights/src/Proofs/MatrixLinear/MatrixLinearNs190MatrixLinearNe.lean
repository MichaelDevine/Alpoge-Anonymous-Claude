import Proofs.MatrixLinear.MatrixLinearNs1852CoreArithmeticMem

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs190
open Matrix Complex CoreArithmeticNs192 Finset MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs2894 MatrixLinearNs642.MatrixLinearNs1852
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef TensorLiouvilleNs68)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem matrix_linear_ne_zero_lem_266 {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem prod_exists_lem_4 {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def matrixMatrixDef_208 : IsMultiplicativeSpectrumPoint g →* AbelianHeightsNs14 g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def val_lt_lem_128 (δ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g R →ₗ[R] AbelianHeightsNs14 g R := .mulRight R (matrixMatrixDef_208 R δ⁻¹) ∘ₗ .mulLeft R (matrixMatrixDef_208 R δ)
variable {R}
theorem matrix_linear_eq_lem_8690 (δ : IsMultiplicativeSpectrumPoint g) : matrixMatrixDef_208 R δ⁻¹ * matrixMatrixDef_208 R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem matrix_linear_eq_lem_2248 (δ : IsMultiplicativeSpectrumPoint g) : matrixMatrixDef_208 R δ * matrixMatrixDef_208 R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem matrix_linear_eq_lem_2560 (δ : IsMultiplicativeSpectrumPoint g) (Y : AbelianHeightsNs14 g R) : val_lt_lem_128 R δ Y = matrixMatrixDef_208 R δ * Y * matrixMatrixDef_208 R δ⁻¹ := rfl
theorem matrix_exists_lem_260 (Y : AbelianHeightsNs14 g R) : val_lt_lem_128 R 1 Y = Y := by rw [matrix_linear_eq_lem_2560, inv_one, map_one, one_mul, mul_one]
theorem artin_galois_mem_lem_802 (a b : IsMultiplicativeSpectrumPoint g) (Y : AbelianHeightsNs14 g R) : val_lt_lem_128 R (a * b) Y = val_lt_lem_128 R a (val_lt_lem_128 R b Y) := by
  simp only [matrix_linear_eq_lem_2560, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem matrix_eq_lem_866 (a : IsMultiplicativeSpectrumPoint g) (Y : AbelianHeightsNs14 g R) : val_lt_lem_128 R a⁻¹ (val_lt_lem_128 R a Y) = Y ∧ val_lt_lem_128 R a (val_lt_lem_128 R a⁻¹ Y) = Y :=
  ⟨by rw [← artin_galois_mem_lem_802, inv_mul_cancel, matrix_exists_lem_260], by rw [← artin_galois_mem_lem_802, mul_inv_cancel, matrix_exists_lem_260]⟩
theorem matrix_eq_lem_942 (δ : IsMultiplicativeSpectrumPoint g) (Y Z : AbelianHeightsNs14 g R) : val_lt_lem_128 R δ (Y * Z) = val_lt_lem_128 R δ Y * val_lt_lem_128 R δ Z := by
  simp only [matrix_linear_eq_lem_2560, mul_assoc]
  rw [← mul_assoc (matrixMatrixDef_208 R δ⁻¹), matrix_linear_eq_lem_8690, one_mul]
end

theorem matrix_eq_lem_2544 (δ : IsMultiplicativeSpectrumPoint g) : toR (matrixMatrixDef_208 ℚ δ) = matrixMatrixDef_208 ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_eq_lem_2308 (δ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g ℚ) : toR (val_lt_lem_128 ℚ δ A) = val_lt_lem_128 ℝ δ (toR A) := by
  have t : ∀ A B : AbelianHeightsNs14 g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [matrix_linear_eq_lem_2560, t, t, matrix_eq_lem_2544, matrix_eq_lem_2544, matrix_linear_eq_lem_2560]
theorem matrix_linear_mem_lem_2224 (sqrtNormIntegralDef : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    arithmeticAction δ.1 τ ∈ absDef_314 g ∧ artinGaloisDef_132 (arithmeticAction δ.1 τ) = val_lt_lem_128 ℝ δ (artinGaloisDef_132 τ) := by
  obtain ⟨a, b, -⟩ := ((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 δ).1).2 τ h
  rw [(sqrtNormIntegralDef g).1, b, show toR (combinatoricsGraphDef_32 δ.1) = matrixMatrixDef_208 ℝ δ from matrix_eq_lem_2544 δ, inv_eq_left_inv (matrix_linear_eq_lem_8690 δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : IsMultiplicativeSpectrumPoint g} (h : δ ∈ PolynomialRingsNs300 𝔥) : ∀ Y ∈ matrixLinearDef_666 𝔥, val_lt_lem_128 ℝ δ Y ∈ matrixLinearDef_666 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ matrixLinearDef_666 𝔥, val_lt_lem_128 ℝ δ Y ∈ matrixLinearDef_666 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (matrixLinearDef_666 𝔥).comap (val_lt_lem_128 ℝ δ))).2 ?_ y) (fun Y y => by rwa [matrix_exists_lem_260])
    (fun a b _ _ ha hb Y y => by rw [artin_galois_mem_lem_802]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * matrixMatrixDef_208 ℝ δ⁻¹) e).symm)⟩
    change _ = _ * matrixMatrixDef_208 ℝ δ * matrixMatrixDef_208 ℝ δ⁻¹
    rw [mul_assoc, matrix_linear_eq_lem_2248, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (val_lt_lem_128 ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((matrix_eq_lem_866 a Z.1).1.symm.trans ((congrArg (val_lt_lem_128 ℝ a⁻¹) (congrArg Subtype.val e)).trans (matrix_eq_lem_866 a Z'.1).1))) ⟨Y, y⟩
    rw [← show val_lt_lem_128 ℝ a Z.1 = Y from congrArg Subtype.val e, (matrix_eq_lem_866 a _).1]
    exact Z.2

variable (c : CombinatoricsGraphNs30 L J₀ g m)
def PolynomialRingsNs756 (δ : IsMultiplicativeSpectrumPoint g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', val_lt_lem_128 ℝ δ (contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c w) = contDef_18 ℝ c (M *ᵥ x) + submoduleZmodSubmoduleDef ℝ c w'

variable {c} (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) {a b : IsMultiplicativeSpectrumPoint g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem matrix_linear_iff_lem_766 : PolynomialRingsNs756 c 1 1 := fun x w => ⟨w, by rw [matrix_exists_lem_260, one_mulVec]⟩
theorem matrix_eq_lem_592 (h : PolynomialRingsNs756 c a M) (k : PolynomialRingsNs756 c b M') : PolynomialRingsNs756 c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [artin_galois_mem_lem_802, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem abelian_heights_eq_lem_2138 (h : PolynomialRingsNs756 c a M) (k : PolynomialRingsNs756 c a M') : M = M' := mvpoly_poly_coeff_eq_lem_76 fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  matrix_linear_eq_lem_11976 c h₀ (matrix_eq_lem_1214 c w) (matrix_eq_lem_1214 c w') (e.symm.trans e')
theorem matrix_eq_lem_2332 (z : a ∈ PolynomialRingsNs300 c.complexAnalyticDef_2) (h : PolynomialRingsNs756 c a M) (i : M' * M = 1) : PolynomialRingsNs756 c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (matrix_linear_iff_lem_1258 c _).1 (nz (inv_mem z) _ ((matrix_linear_iff_lem_1258 c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (matrix_eq_lem_866 a _).2] at e'
  exact ⟨w', by rw [e, matrix_linear_eq_lem_11976 c h₀ (matrix_eq_lem_1214 c w) (matrix_eq_lem_1214 c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem matrix_linear_eq_lem_2434 (h : PolynomialRingsNs756 c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := mvpoly_poly_coeff_eq_lem_76 fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← matrix_linear_eq_lem_2164 c x y 0 0, map_sub, matrix_eq_lem_942, matrix_eq_lem_942, e, e', matrix_linear_eq_lem_2164, mulVec_mulVec, mulVec_mulVec] at e''
  exact matrix_linear_eq_lem_11976 c h₀ (matrix_eq_lem_1214 c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem matrix_linear_prop_lem_1908 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (p : IsPolynomialRingsExistsPred100) (h : PolynomialRingsNs756 c a M) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (o : c.ArtinGaloisNs2824 τ x) :
    c.ArtinGaloisNs2824 (arithmeticAction a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := matrix_linear_mem_lem_2224 sqrtNormIntegralDef a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← abs_exists_lem_170, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((core_arithmetic_mem_lem_390 l1 s).2 ((matrix_linear_iff_lem_1258 c _).2 ⟨_, _, e'⟩))
  rw [o'.2, abs_exists_lem_170, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (matrix_linear_eq_lem_11976 c h₀ (matrix_eq_lem_1214 c _) (matrix_eq_lem_1214 c w) e') ▸ o'
theorem matrix_linear_exists_lem_870 (z : a ∈ PolynomialRingsNs300 c.complexAnalyticDef_2) (w : Fin m → ℝ) : ∃ w', val_lt_lem_128 ℝ a (submoduleZmodSubmoduleDef ℝ c w) = submoduleZmodSubmoduleDef ℝ c w' := by
  obtain ⟨y, w', e⟩ := (matrix_linear_iff_lem_1258 c _).1 (nz z _ ((matrix_linear_iff_lem_1258 c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := matrix_linear_eq_lem_11976 c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (matrix_linear_iff_lem_1258 c _).1 (nz (inv_mem z) _ ((matrix_linear_iff_lem_1258 c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (matrix_eq_lem_866 a (contDef_18 ℝ c u)).2, f]
    exact (matrix_eq_lem_942 _ _ _).symm.trans ((congrArg _ ((matrix_eq_lem_1214 c w u').add_right (matrix_eq_lem_2148 c w v)).eq).trans (matrix_eq_lem_942 _ _ _)))
    (matrix_eq_lem_1214 c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem matrix_prop_lem_20 (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ PolynomialRingsNs300 c.complexAnalyticDef_2, TensorLiouvilleNs68 N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, PolynomialRingsNs756 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := exp_prod_ne_zero_lem (R := ℚ) c h₀
  obtain ⟨D, k, CoreArithmeticNs646, hk⟩ := prod_exists_lem_4 fun p : Fin n × artinGaloisDef_1040 g × artinGaloisDef_1040 g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, PolynomialRingsNs1206, hl⟩ := prod_exists_lem_4 fun p : Fin n × artinGaloisDef_1040 g × artinGaloisDef_1040 g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos PolynomialRingsNs1206 CoreArithmeticNs646, fun a z h => ?_⟩
  choose V hV using h
  let q : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : AbelianHeightsNs14 g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, val_lt_lem_128 ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : matrixMatrixDef_208 ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have matrix_linear_eq_lem_9940 : val_lt_lem_128 ℚ a (c.ρ j) = c.ρ j + (matrixMatrixDef_208 ℚ a * c.ρ j - c.ρ j * matrixMatrixDef_208 ℚ a) * matrixMatrixDef_208 ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), matrix_linear_eq_lem_2248, mul_one, add_sub_cancel, matrix_linear_eq_lem_2560]
    rw [matrix_linear_eq_lem_9940, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = matrixMatrixDef_208 ℚ a⁻¹ from rfl]
    generalize matrixMatrixDef_208 ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = contDef_18 ℚ c (Pi.single j 1) + submoduleZmodSubmoduleDef ℚ c 0 := fun j => by
    rw [map_zero, add_zero, contDef_18, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), val_lt_lem_128 ℝ a (toR (c.ρ j)) = contDef_18 ℝ c (fun i => X i) + submoduleZmodSubmoduleDef ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 ((((core_arithmetic_le_lem_1308 g).2.2 c.complexAnalyticDef_2).2.1 (val_lt_lem_128 ℚ a (c.ρ j))).1 (by
      rw [matrix_linear_eq_lem_2308]
      exact nz z _ (Submodule.subset_span ⟨_, (matrix_linear_iff_lem_690 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← matrix_linear_eq_lem_2308, e, matrix_linear_eq_lem_1430, matrix_eq_lem_174, matrix_eq_lem_2822]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := matrix_linear_exists_lem_870 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show contDef_18 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem matrix_linear_prop_lem_180 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (p : IsPolynomialRingsExistsPred100) (o : IsMatrixLinearExistsPred158) (z : a ∈ PolynomialRingsNs300 c.complexAnalyticDef_2) {γ : GL (Fin n) ℤ} (h : PolynomialRingsNs756 c a (artinGaloisDef_1108 ℝ γ)) :
    IsMatrixLinearEqPred634 L J₀ γ := by
  have k : ∀ {a M}, PolynomialRingsNs756 c a M → ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, M *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => matrix_linear_mem_lem_904 p h₀ (matrix_linear_prop_lem_1908 h₀ l1 sqrtNormIntegralDef p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (matrix_eq_lem_2332 h₀ z h (matrix_linear_eq_lem_8980 γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (matrix_linear_eq_lem_2434 h₀ h _).trans (congrArg (ad L ℝ · * artinGaloisDef_1108 ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change artinGaloisDef_1108 ℝ γ *ᵥ artinGaloisDef_1108 ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]

omit h₀
theorem core_arithmetic_eq_lem_20596 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (p : IsPolynomialRingsExistsPred100) (o : IsMatrixLinearExistsPred158) : IsArtinGaloisEqPred2246 := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, polynomial_rings_iff_lem_290⟩ ha => by
  obtain ⟨N, MatrixLinearNs996, hN⟩ := matrix_prop_lem_20 c h₀ core_arithmetic_le_lem_1308
  let Λ : Subgroup (PolynomialRingsNs300 c.complexAnalyticDef_2) :=
    { carrier := {δ | ∃ γ ∈ Γ, PolynomialRingsNs756 c δ.1 (artinGaloisDef_1108 ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [matrix_eq_lem_1670]; exact matrix_linear_iff_lem_766⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [matrix_eq_lem_940]; exact matrix_eq_lem_592 h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, matrix_eq_lem_2332 h₀ δ.2 h (matrix_linear_eq_lem_8980 γ).2⟩ }
  let red : PolynomialRingsNs300 c.complexAnalyticDef_2 → AbelianHeightsNs14 g (ZMod N) := fun δ => matrixMatrixDef_208 (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, PolynomialRingsNs756 c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show matrixMatrixDef_208 (ZMod N) 1 = matrixMatrixDef_208 (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show matrixMatrixDef_208 (ZMod N) u.1 = matrixMatrixDef_208 (ZMod N) v.1 from e, matrix_linear_eq_lem_8690]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), PolynomialRingsNs756 c (u⁻¹ * v).1 (artinGaloisDef_1108 ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((abelian_heights_eq_lem_2138 h₀ (matrix_eq_lem_592 hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact matrix_linear_iff_lem_766)).trans matrix_eq_lem_1670.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := polynomial_rings_iff_lem_290 γ (matrix_linear_prop_lem_180 h₀ l1 sqrtNormIntegralDef p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨MatrixLinearNs996.ne'⟩
  refine ⟨Λ, matrix_linear_ne_zero_lem_266 Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := matrix_eq_lem_592 (matrix_eq_lem_2332 h₀ (Subtype.prop _) (h1 u) (matrix_linear_eq_lem_8980 _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← matrix_eq_lem_940, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := matrix_linear_prop_lem_1908 h₀ l1 sqrtNormIntegralDef p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end MatrixLinearNs642.MatrixLinearNs190
