import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs2894
open Matrix Complex CoreArithmeticNs192 Finset MatrixLinearNs642.B
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 MatrixLinearNs2856 ArtinGaloisNs2432 MatrixLinearNs2338 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem matrix_linear_lt_of_matrix_lem_10 {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem matrix_linear_lt_lem_26 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {A : AbelianHeightsNs14 g ℝ} (a : PolynomialRingsNs660 A) (n : A ≠ 0) :
    0 < (A * (artinGaloisDef_132 τ * A * artinGaloisDef_132 τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine matrix_linear_lt_of_matrix_lem_10 p ?_ n
  unfold PolynomialRingsNs660 at a
  unfold matrixMatrixDef_250
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * artinGaloisDef_132 τ - a * artinGaloisDef_132 τ

variable (L) in
abbrev mvpolyPolyDef_720 (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem core_arithmetic_eq_lem_19180 {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * mvpolyPolyDef_720 L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, mvpolyPolyDef_720, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : CombinatoricsGraphNs30 L J₀ g m)

theorem exp_prod_ne_zero_lem {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) :
    ∃ π : AbelianHeightsNs14 g R →ₗ[R] Fin n → R, ∀ x w, π (contDef_18 R c x + submoduleZmodSubmoduleDef R c w) = x := by
  obtain ⟨p, hp⟩ := ((submoduleZmodSubmoduleDef R c).range.mkQ ∘ₗ contDef_18 R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact matrix_linear_eq_lem_11976 c h₀ (fun _ => Commute.zero_left _) (matrix_eq_lem_1214 c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (submoduleZmodSubmoduleDef R c).range.mkQ, fun x w => ?_⟩
  have : (submoduleZmodSubmoduleDef R c).range.mkQ (submoduleZmodSubmoduleDef R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem submodule_abs_mem_lem_8 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {𝔥 : Lie g} (h : MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔥) {Y : AbelianHeightsNs14 g ℝ} (y : Y ∈ matrixLinearDef_666 𝔥) : PolynomialRingsNs660 Y := by
  obtain ⟨𝔰, h1, h2⟩ := (core_arithmetic_le_lem_2090 g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem matrix_eq_lem_1048 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (y : Fin n → ℝ) : PolynomialRingsNs660 (contDef_18 ℝ c y) :=
  submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 (submodule_iff_lem_164 c core_arithmetic_le_lem_2090) ((matrix_linear_iff_lem_1258 c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def matrix_linear_eq_zero_of_norm_lem_2 (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_8 (x y : Fin n → R) : x ⬝ᵥ matrix_linear_eq_zero_of_norm_lem_2 c R *ᵥ y = (contDef_18 R c x * contDef_18 R c y).trace := by
  rw [contDef_18, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem matrix_eq_zero_lem_122 : (matrix_linear_eq_zero_of_norm_lem_2 c R)ᵀ = matrix_linear_eq_zero_of_norm_lem_2 c R := Matrix.ext fun i j => by
  rw [transpose_apply, matrix_linear_eq_zero_of_norm_lem_2, of_apply, of_apply, trace_mul_comm]
theorem matrix_linear_eq_zero_lem_984 (x : Fin n → R) : (ad L R x)ᵀ * matrix_linear_eq_zero_of_norm_lem_2 c R + matrix_linear_eq_zero_of_norm_lem_2 c R * ad L R x = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, coeff_tot_deg_eq_of_mvpoly_poly_lem_8, coeff_tot_deg_eq_of_mvpoly_poly_lem_8,
    matrix_linear_eq_lem_8188, matrix_linear_eq_lem_8188, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (contDef_18 R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.matrixLinearDef_28 x * c.matrixLinearDef_28 x = -1)
include s
theorem sum_eq_lem_1106 (y : Fin n → ℝ) : contDef_18 ℝ c (mvpolyPolyDef_720 L x *ᵥ y) = -(c.matrixLinearDef_28 x * contDef_18 ℝ c y * c.matrixLinearDef_28 x) := by
  have e := matrix_linear_eq_lem_8294 c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← matrix_linear_eq_lem_8294]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.matrixLinearDef_28 x - c.matrixLinearDef_28 x * e + s * contDef_18 ℝ c y + contDef_18 ℝ c y * s

theorem convexMeasureDef_696 : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : mvpolyPolyDef_720 L x * ad L ℝ x = -ad L ℝ x := mvpoly_poly_coeff_eq_lem_76 fun u y => congrArg _ (lin_indep_inj_eq_lem_4 c (by
    have e := matrix_linear_eq_lem_8294 c x y
    rw [← mulVec_mulVec, sum_eq_lem_1106 c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.matrixLinearDef_28 x * e * c.matrixLinearDef_28 x - e - s * contDef_18 ℝ c y * c.matrixLinearDef_28 x + c.matrixLinearDef_28 x * contDef_18 ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [mvpolyPolyDef_720, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem matrix_linear_eq_lem_4870 (y : Fin n → ℝ) : ad L ℝ y * mvpolyPolyDef_720 L x = mvpolyPolyDef_720 L x * ad L ℝ (mvpolyPolyDef_720 L x *ᵥ y) :=
  mvpoly_poly_coeff_eq_lem_76 fun u v => congrArg _ (lin_indep_inj_eq_lem_4 c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_8188, sum_eq_lem_1106 c s, sum_eq_lem_1106 c s, matrix_linear_eq_lem_8188, sum_eq_lem_1106 c s]
    linear_combination (norm := noncomm_ring) c.matrixLinearDef_28 x * contDef_18 ℝ c v * c.matrixLinearDef_28 x * contDef_18 ℝ c y * s
      - s * contDef_18 ℝ c y * c.matrixLinearDef_28 x * contDef_18 ℝ c v * c.matrixLinearDef_28 x))
end

variable {c}
theorem matrix_linear_eq_lem_7038 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) : c.matrixLinearDef_28 x * c.matrixLinearDef_28 x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem matrix_linear_mem_lem_498 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) : (-(matrix_linear_eq_zero_of_norm_lem_2 c ℝ * mvpolyPolyDef_720 L x)).PosDef :=
  .of_dotProduct_mulVec_pos (core_arithmetic_eq_lem_19180 (matrix_eq_zero_lem_122 c) (matrix_linear_eq_zero_lem_984 c x)) fun y sumDef_200 => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, coeff_tot_deg_eq_of_mvpoly_poly_lem_8, sum_eq_lem_1106 c (matrix_linear_eq_lem_7038 l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact matrix_linear_lt_lem_26 l1 h.1.1 (matrix_eq_lem_1048 c core_arithmetic_le_lem_2090 y) fun e => sumDef_200 (lin_indep_inj_eq_lem_4 c (e.trans (map_zero _).symm))

theorem convex_measure_iff_lem_96 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) : x ∈ matrix_linear_nonempty_lem_12 L :=
  ⟨convexMeasureDef_696 c (matrix_linear_eq_lem_7038 l1 h), .of_dotProduct_mulVec_pos (core_arithmetic_eq_lem_19180 matrix_eq_zero_lem_248 (matrix_eq_zero_lem_202 x)) fun y sumDef_200 => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, matrix_linear_eq_lem_12614, ← trace_neg, ← mul_neg]
    refine matrix_linear_lt_of_matrix_lem_10 (matrix_linear_mem_lem_498 l1 core_arithmetic_le_lem_2090 h) ?_ fun e => sumDef_200 (matrix_linear_eq_zero_lem_210 h₀ e)
    have a := matrix_linear_eq_zero_lem_984 c y
    have b := matrix_linear_eq_lem_4870 c (matrix_linear_eq_lem_7038 l1 h) y
    change _ = _ * -ad L ℝ (mvpolyPolyDef_720 L x *ᵥ y)
    generalize ad L ℝ (mvpolyPolyDef_720 L x *ᵥ y) = E at *
    generalize mvpolyPolyDef_720 L x = θ at *
    linear_combination (norm := noncomm_ring) matrix_linear_eq_zero_of_norm_lem_2 c ℝ * b - a * θ⟩

variable (c)
def matrix_linear_eq_lem_6526 : Lie g := { (contDef_18 ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, matrix_linear_eq_lem_8188 c x y⟩ }

theorem matrix_linear_mem_lem_480 {k : ℕ} (𝔨 : Lie g) (v : Fin k → AbelianHeightsNs14 g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ matrixLinearDef_666 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (matrixLinearDef_666 𝔨).sum_mem fun i _ => (matrixLinearDef_666 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem submodule_iff_lem_180 (Y : AbelianHeightsNs14 g ℝ) : Y ∈ matrixLinearDef_666 (matrix_linear_eq_lem_6526 c) ↔ ∃ x, contDef_18 ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (contDef_18 ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (matrix_eq_lem_174 c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact matrix_linear_mem_lem_480 (matrix_linear_eq_lem_6526 c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem matrix_linear_exists_lem_1256 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_5530 : ArtinGaloisNs2432) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2) : ∃ x, c.ArtinGaloisNs2824 τ x := by
  have o := matrix_linear_mem_lem_1350 c l1
  obtain ⟨N, e, -⟩ := (val_fld_5530 g c.τ₀).2.1 _ (val_eq_lem_8 core_arithmetic_le_lem_2090 o)
  have N' : ArtinGaloisNs1668 (matrix_linear_eq_lem_6526 c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => submodule_iff_lem_164 c core_arithmetic_le_lem_2090 A ((matrix_linear_iff_lem_690 c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (submodule_iff_lem_180 c _).2 (by rw [o.2, ← a, matrix_eq_lem_174, matrix_linear_eq_lem_8294, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (submodule_iff_lem_180 c _).1 (((val_fld_3436 g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [matrix_linear_eq_lem_11828 l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (submodule_iff_lem_180 c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [abs_exists_lem_170, map_add, map_smul, hy, o.2, abs_exists_lem_170]
  module

theorem artin_galois_iff_lem_332 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_5530 : ArtinGaloisNs2432) (a3 : MatrixLinearNs2338) : IsPolynomialRingsExistsPred100 := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := exp_prod_ne_zero_lem (R := ℝ) c h₀
  have h_eq_hyp_7248 := matrix_linear_mem_lem_1350 c l1
  have e : ∀ τ x, c.ArtinGaloisNs2824 τ x → (1 / 2 : ℝ) • π (artinGaloisDef_132 τ) = x := fun τ x o => by
    rw [o.2, abs_exists_lem_170, ← map_smul (contDef_18 ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (IsAbsExistsPred6 c.complexAnalyticDef_2) := by
    obtain ⟨N, e, -⟩ := (val_fld_5530 g c.τ₀).2.1 _ (val_eq_lem_8 core_arithmetic_le_lem_2090 h_eq_hyp_7248)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.IsAbsExistsPred156]
    exact ch.conv.isPreconnected.image _ ch.artin_galois_prop_lem_1672.continuousOn
  obtain ⟨x, o⟩ := matrix_linear_exists_lem_1256 c l1 core_arithmetic_le_lem_2090 val_fld_3436 val_fld_5530 h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (artinGaloisDef_132 τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := IsAbsExistsPred6 c.complexAnalyticDef_2) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, h_eq_hyp_7248.1, e _ _ h_eq_hyp_7248⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := matrix_linear_exists_lem_1256 c l1 core_arithmetic_le_lem_2090 val_fld_3436 val_fld_5530 h
  exact (congrArg (· ∈ matrix_linear_nonempty_lem_12 L) (e _ _ o)).mpr (convex_measure_iff_lem_96 l1 core_arithmetic_le_lem_2090 h₀ o)

variable {c}
theorem matrix_linear_mem_lem_904 (p : IsPolynomialRingsExistsPred100) (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) : x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  inj_eq_lem_454 c (o.2.symm.trans h.2) ▸ d

end MatrixLinearNs642.MatrixLinearNs2894
