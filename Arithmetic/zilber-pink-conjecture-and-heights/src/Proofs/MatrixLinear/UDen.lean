import Proofs.MatrixLinear.BMvpolyPolyCoeff
import Proofs.CoreArithmetic.CoreArithmeticNs1442SumProd16
import Proofs.MatrixLinear.CoreArithmeticNs4000Term

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.U
open Matrix CoreArithmeticNs192 MatrixLinearNs642.B
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint artinGaloisDef_1040 arithmeticAction IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ConvexMeasureNs386 IsArtinGaloisExistsPred504 PolynomialRingsNs136 MatrixLinearNs1934 matrixMatrixDef_80)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 IsMatrixLinearEqPred634)
open CoreArithmeticNs192.CoreArithmeticNs1442.N (sumProdDef_16 card_iff_lem_18 core_arithmetic_eq_lem_25754 core_arithmetic_eq_lem_188 core_arithmetic_eq_lem_8180 core_arithmetic_eq_lem_22642 core_arithmetic_exists_lem_870 artin_galois_eq_lem_3514 core_arithmetic_ne_zero_lem_346 abs_le_lem_1158)
open CoreArithmeticNs192.CoreArithmeticNs1442.N renaming ad → val_lt_lem_128
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → AbelianHeightsNs14 g ℚ) :
    ∃ (D : ℤ) (C : κ → AbelianHeightsNs14 g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, card_iff_lem_18 (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × artinGaloisDef_1040 g × artinGaloisDef_1040 g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [card_iff_lem_18, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem matrix_eq_lem_942 (δ ε : IsMultiplicativeSpectrumPoint g) (Y) : val_lt_lem_128 (δ * ε) Y = val_lt_lem_128 δ (val_lt_lem_128 ε Y) := by
  rw [core_arithmetic_eq_lem_188, core_arithmetic_eq_lem_188, core_arithmetic_eq_lem_188]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem matrix_exists_lem_260 (Y : AbelianHeightsNs14 g ℝ) : val_lt_lem_128 1 Y = Y := by
  rw [core_arithmetic_eq_lem_188, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem core_arithmetic_le_lem_3728 {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : CombinatoricsGraphNs30 L J₀ g m}

theorem mvpolyPolyDef_720 (l1 : coefficientNorm) {τ x} (h : c.ArtinGaloisNs2824 τ x) (u) :
    artinGaloisDef_132 τ * contDef_18 ℝ c u * artinGaloisDef_132 τ = -contDef_18 ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← matrix_linear_eq_lem_8294,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (contDef_18 ℝ c _),
    ← smul_mul_assoc 2 (contDef_18 ℝ c _), ← matrix_linear_eq_lem_8294, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * contDef_18 ℝ c u + contDef_18 ℝ c u * a

theorem MatrixLinearSizeNs (l1 : coefficientNorm) {τ x} (h : c.ArtinGaloisNs2824 τ x) (w) : artinGaloisDef_132 τ * submoduleZmodSubmoduleDef ℝ c w * artinGaloisDef_132 τ = -submoduleZmodSubmoduleDef ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show submoduleZmodSubmoduleDef ℝ c w * c.matrixLinearDef_28 x = c.matrixLinearDef_28 x * _ from ((matrix_eq_lem_1214 c w x).smul_right 2).add_right (matrix_eq_lem_2148 c w _), mul_assoc, a,
    mul_neg_one]

theorem matrix_linear_eq_lem_11862 {γ} (h : IsMatrixLinearEqPred634 L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (artinGaloisDef_1108 ℝ γ *ᵥ x) ^ 2) * artinGaloisDef_1108 ℝ γ =
    artinGaloisDef_1108 ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← matrix_linear_eq_lem_11240 h, ← mul_assoc,
    ← matrix_linear_eq_lem_11240 h, mul_assoc]

theorem coreArithmeticDef_62 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (x w) : PolynomialRingsNs660 (contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c w) := by
  obtain ⟨s, a, b⟩ := (core_arithmetic_le_lem_2090 g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (submodule_iff_lem_164 c core_arithmetic_le_lem_2090 A h)) ((matrix_linear_iff_lem_1258 c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (p : J₀ ∈ matrix_linear_nonempty_lem_12 L) : ∃ C : ℝ, ∀ γ, IsMatrixLinearEqPred634 L J₀ γ → ∀ τ, c.ArtinGaloisNs2824 τ (artinGaloisDef_1108 ℝ γ *ᵥ J₀) → ∀ i,
    sumProdDef_16 (artinGaloisDef_132 τ) (contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ *ᵥ Pi.single i 1)) (contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := core_arithmetic_le_lem_3728 p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (contDef_18 ℝ c u * contDef_18 ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [complex_analytic_eq_lem_734, complex_analytic_eq_lem_734, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have IsMatrixSumEqPred2 := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((matrix_linear_mem_lem_2370 L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (artinGaloisDef_1108 ℝ γ⁻¹ * ((matrix_linear_mem_lem_2370 L ℝ)⁻¹ * T * artinGaloisDef_1108 ℝ γ))) *ᵥ v =
      sumProdDef_16 (artinGaloisDef_132 τ) (contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ *ᵥ u)) (contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ *ᵥ v)) := fun u v => by
    rw [sumProdDef_16, mvpolyPolyDef_720 l1 o, neg_mul (contDef_18 ℝ c _), trace_neg, ← hT, mulVec_mulVec u, matrix_linear_eq_lem_11862 a, ← IsMatrixSumEqPred2,
      transpose_neg, transpose_mul, matrix_eq_zero_lem_248, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (matrix_linear_mem_lem_2370 L ℝ),
      show matrix_linear_mem_lem_2370 L ℝ * artinGaloisDef_1108 ℝ γ⁻¹ = (artinGaloisDef_1108 ℝ γ)ᵀ * matrix_linear_mem_lem_2370 L ℝ by
        conv_lhs => rw [← det_ne_zero_lem_166 a, mul_assoc, (matrix_linear_eq_lem_8980 γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_14 p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, sumProdDef_16, sumProdDef_16,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (abs_le_lem_1158 l1 o.1.1 (by simpa using coreArithmeticDef_62 (c := c) core_arithmetic_le_lem_2090 _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (artinGaloisDef_1108 ℝ γ), (matrix_linear_eq_lem_8980 γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem matrix_linear_eq_lem_1176 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (red : IsArtinGaloisExistsPred504) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs1934) (pt : IsPolynomialRingsExistsPred100) : IsAbsMemPred8 := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.ArtinGaloisNs2824 (a γ c.τ₀) (artinGaloisDef_1108 ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (matrix_linear_mem_lem_1350 c l1)
  have sg : ∀ (δ : IsMultiplicativeSpectrumPoint g), ∀ τ ∈ absDef_314 g, arithmeticAction δ.1 τ ∈ absDef_314 g := fun δ τ s => by
    rw [(sqrtNormIntegralDef g).1]; exact (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, abelianHeightsDef_526, red⟩ := red g
    obtain ⟨r', r1, witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_3180 g r abelianHeightsDef_526
    obtain ⟨B, witt_subspace_le_lem_560⟩ := witt_subspace_le_lem_560 (artinGaloisDef_1040 g) r' r1
    obtain ⟨D, C, CoreArithmeticNs646, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 core_arithmetic_le_lem_2090 p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → AbelianHeightsNs14 g ℤ,
        (∀ γ i, matrixMatrixDef_80 (F γ (.inl i)) = (D : ℝ) • val_lt_lem_128 (δ γ) (contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, matrixMatrixDef_80 (F γ (.inr k)) = (D : ℝ) • val_lt_lem_128 (δ γ) (submoduleZmodSubmoduleDef ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, core_arithmetic_eq_lem_188, mulVec_single_one, complex_analytic_eq_lem_734, Finset.smul_sum]
          refine (map_mul card_iff_lem_18 _ _).trans (congrArg (· * _) ((map_mul card_iff_lem_18 _ _).trans (congrArg _
            ((map_sum card_iff_lem_18 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, core_arithmetic_eq_lem_188, submoduleZmodSubmoduleDef, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul card_iff_lem_18 _ _).trans (congrArg (· * _) ((map_mul card_iff_lem_18 _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, val_lt_lem_128 (δ γ) (contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • matrixMatrixDef_80 (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ CoreArithmeticNs646, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, val_lt_lem_128 (δ γ) (submoduleZmodSubmoduleDef ℝ c w) = ∑ i, (w i / D) • matrixMatrixDef_80 (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ CoreArithmeticNs646, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, PolynomialRingsNs660 (contDef_18 ℝ c x) := fun x => by simpa using coreArithmeticDef_62 (c := c) core_arithmetic_le_lem_2090 x 0
    have s2 : ∀ w, PolynomialRingsNs660 (submoduleZmodSubmoduleDef ℝ c w) := fun w => by simpa using coreArithmeticDef_62 (c := c) core_arithmetic_le_lem_2090 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-submoduleZmodSubmoduleDef ℝ c (Pi.single k 1) * submoduleZmodSubmoduleDef ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have IsMvpolyPolyCardExistsPred10 : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 CoreArithmeticNs646
      refine witt_subspace_le_lem_560 _ _ _ (Set.range (F γ)) (witt_subspace_eq_lem_3180 _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [core_arithmetic_ne_zero_lem_346 l1 (sg _ _ s) (core_arithmetic_eq_lem_22642 _ (s1 _)), core_arithmetic_exists_lem_870 sqrtNormIntegralDef _ s, core_arithmetic_eq_lem_8180]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [core_arithmetic_ne_zero_lem_346 l1 (sg _ _ s) (core_arithmetic_eq_lem_22642 _ (s2 _)), core_arithmetic_exists_lem_870 sqrtNormIntegralDef _ s, core_arithmetic_eq_lem_8180, sumProdDef_16, MatrixLinearSizeNs l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [artin_galois_eq_lem_3514 l1 (sg _ _ s) (core_arithmetic_eq_lem_22642 _ (s1 _)), core_arithmetic_exists_lem_870 sqrtNormIntegralDef _ s, ← map_mul, ← map_mul, mvpolyPolyDef_720 l1 (o γ), map_neg,
            mulVec_mulVec, show _ * artinGaloisDef_1108 ℝ γ.1 = _ from matrix_linear_eq_lem_11862 (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [artin_galois_eq_lem_3514 l1 (sg _ _ s) (core_arithmetic_eq_lem_22642 _ (s2 _)), core_arithmetic_exists_lem_870 sqrtNormIntegralDef _ s, ← map_mul, ← map_mul, MatrixLinearSizeNs l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have core_arithmetic_iff_lem_206 : ∀ (ε : IsMultiplicativeSpectrumPoint g) Y, val_lt_lem_128 ε⁻¹ (val_lt_lem_128 ε Y) = Y := fun ε Y => by rw [← matrix_eq_lem_942, inv_mul_cancel, matrix_exists_lem_260]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, val_lt_lem_128 ε (contDef_18 ℝ c v) = contDef_18 ℝ c (artinGaloisDef_1108 ℝ γ.1 *ᵥ v)) ∧ ∀ w, val_lt_lem_128 ε (submoduleZmodSubmoduleDef ℝ c w) = submoduleZmodSubmoduleDef ℝ c w}
        one_mem' := ⟨1, fun v => by rw [matrix_exists_lem_260, Subgroup.coe_one, matrix_eq_lem_1670, one_mulVec], fun _ => matrix_exists_lem_260 _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [matrix_eq_lem_942, a', a, Subgroup.coe_mul, matrix_eq_lem_940, mulVec_mulVec], fun w => by rw [matrix_eq_lem_942, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← core_arithmetic_iff_lem_206 ε (contDef_18 ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (matrix_linear_eq_lem_8980 γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (core_arithmetic_iff_lem_206 _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (IsMvpolyPolyCardExistsPred10 γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [matrix_eq_lem_942, g2, ← e, ← g2, core_arithmetic_iff_lem_206]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, matrix_eq_lem_940, ← mulVec_mulVec, ← core_arithmetic_iff_lem_206 (δ γ) (contDef_18 ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (matrix_linear_eq_lem_8980 γ'.1).1, one_mulVec, matrix_eq_lem_942]
    · obtain ⟨x, w, rfl⟩ := (matrix_linear_iff_lem_690 c A).1 h
      refine ⟨_, (matrix_linear_iff_lem_690 c _).2 ⟨artinGaloisDef_1108 ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change card_iff_lem_18 _ * toR _ = toR _ * card_iff_lem_18 _
      rw [matrix_linear_eq_lem_1430, matrix_linear_eq_lem_1430, matrix_eq_lem_174, matrix_eq_lem_174, matrix_eq_lem_2822, show (fun i => ((artinGaloisDef_1108 ℚ γ.1 *ᵥ x) i : ℝ)) = artinGaloisDef_1108 ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, core_arithmetic_eq_lem_188, mul_assoc, core_arithmetic_eq_lem_25754, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, core_arithmetic_exists_lem_870 sqrtNormIntegralDef _ h.1, q.2, abs_exists_lem_170, abs_exists_lem_170, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, abelianHeightsDef_526, H⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 p.2
    choose b hb using fun j => exists_nat_ge
      ((-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : artinGaloisDef_1108 ℝ γ.1 *ᵥ J₀ = J₀ := inj_eq_lem_454 c ((o γ).2.symm.trans ((congrArg artinGaloisDef_132 (h _ (matrix_linear_mem_lem_1350 c l1).1)).trans (matrix_linear_mem_lem_1350 c l1).2))
    have t := matrix_linear_eq_lem_11862 (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) abelianHeightsDef_526.le).trans
      (H (artinGaloisDef_1108 ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, det_ne_zero_lem_166 (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' abelianHeightsDef_526] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end MatrixLinearNs642.U
