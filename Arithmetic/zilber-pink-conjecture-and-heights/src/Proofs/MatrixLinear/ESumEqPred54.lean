import Proofs.MatrixLinear.EMatrixLinearMem
import Proofs.MatrixLinear.EArtinGalois934
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.CoreArithmetic.KPolynomialRingsNs1906
import Proofs.MatrixLinear.SMatrixLinearEqPart3

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.E
open Matrix PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 Filter
open MixedShimura.S hiding matrix_linear_mem_of_finrank_submodule_lem MatrixLinearNs2040
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs410 IsArtinGaloisEqPred1018 MatrixLinearNs44 diff_deriv_eq_lem IsArtinGaloisLePred46)
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14)
open OptimalSubvarieties (linearRecurrenceDef IsMatrixLinearIffPred110)
variable {s : Sc} {n m g r i j l R : ℕ} {D : SchemesCurvesNs262 n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance mvpoly_poly_coeff_le_lem_92 {x : IsPolynomialRingsEqPred490 n ℚ} [LinearRecurrenceNs138 ℚ s x j] : LinearRecurrenceNs138 K s (matrix_det_eq_lem_2 K x) (j + 1) := ⟨fun y => (LinearRecurrenceNs138.linear_recurrence_le_lem (q := x y.1)).al y.2⟩
instance matrixDef_390 {A : Matrix σ τ ℚ} [LinearRecurrenceNs138 ℚ s A j] : LinearRecurrenceNs138 K s (mvpolyPolyMvpolyDef_106 K A) (j + 1) := .val_fld_6282
instance IsCoreArithmeticLePred4 : LinearRecurrenceNs138 K s (2 : CoreArithmeticNs1920 n K) 2 := ⟨one_add_one_eq_two (R := CoreArithmeticNs1920 n K) ▸ core_arithmetic_le_lem s 2⟩
instance linearRecurrenceDef_38 : LinearRecurrenceNs138 ℚ s (J (Fin g) ℚ) 2 := artinGaloisDef_934 (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact polynomial_rings_exists_lem_10 s _)
theorem IsSumEqPred54 [CoreArithmeticNs1070 s g i] {c : ℚ} {a : AbelianHeightsNs14 g ℚ} {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {S : OptimalSubvarieties.MatrixLinearNs1734 r ℚ} [LinearRecurrenceNs138 ℚ s c i] [LinearRecurrenceNs138 ℚ s a i] [LinearRecurrenceNs138 ℚ s v i] [LinearRecurrenceNs138 ℚ s S i] :
    PureShimuraBounds.MatrixLinearNs1734 (s.convex_measure_le_lem_54 (i + 6)) (linearRecurrenceDef c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective y <;>
    simp only [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact polynomial_rings_exists_lem_10 s _
variable [u : PolynomialRingsNs1906 s D.L 0] [LinearRecurrenceNs138 ℚ s D.w 0]
instance coreArithmeticDef_1054 : LinearRecurrenceNs138 K s (W D K) 4 := ⟨by unfold W; exact core_arithmetic_le_lem s _⟩
instance h_step_hyp_55792 : LinearRecurrenceNs138 K s (CoreArithmeticNs20 D K) 9 := have := u.dim; ⟨by unfold CoreArithmeticNs20; exact core_arithmetic_le_lem s _⟩
instance matrix_linear_exists_lem_950 : LinearRecurrenceNs138 K s (PolynomialRingsNs244 D K) 9 := have := u.dim; ⟨by unfold PolynomialRingsNs244; exact core_arithmetic_le_lem s _⟩
instance h_step_hyp_12134 : LinearRecurrenceNs138 K s (BinaryPolynomial D K) 9 := have := u.dim; ⟨by unfold BinaryPolynomial; exact core_arithmetic_le_lem s _⟩
instance h_step_hyp_3876 {χ : IsPolynomialRingsEqPred490 n ℚ} [LinearRecurrenceNs138 ℚ s χ 0] : LinearRecurrenceNs138 ℚ s (PolynomialRingsNs8 D ℚ χ) 15 := have := u.dim; ⟨by unfold PolynomialRingsNs8; exact core_arithmetic_le_lem s _⟩
instance convexMeasureDef_830 {x : IsPolynomialRingsEqPred490 n ℚ} [LinearRecurrenceNs138 ℚ s x j] : LinearRecurrenceNs138 ℚ s (absDef_436 D ℚ x) (j + 14) := by
  have := u.dim
  have : LinearRecurrenceNs138 ℚ s (D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w) 8 := ⟨core_arithmetic_le_lem s _⟩
  have : LinearRecurrenceNs138 ℚ s ((D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w)⁻¹ • matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w) 10 := ⟨core_arithmetic_le_lem s _⟩
  exact ⟨by unfold absDef_436; exact core_arithmetic_le_lem s _⟩
instance derivSumDef_2 {α : Type} [MatrixLinearNs44 ℝ α] {f : α → IsPolynomialRingsEqPred490 n ℝ} [h : PolynomialRingsNs782 ℝ s f i] [CoreArithmeticNs1070 s l 0] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a ∈ matrixLinearDef_1292 D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (CoreArithmeticNs2824.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem matrix_linear_eq_lem_96 [CoreArithmeticNs1070 s r 0] {J₀ : IsPolynomialRingsEqPred490 n ℝ} (h : ConvexMeasureNs26 D J₀) (χ : Fin r → IsPolynomialRingsEqPred490 n ℚ) [LinearRecurrenceNs138 ℚ s χ 0] (p : ∀ j, S.MatrixLinearNs2040 D J₀ (matrix_det_eq_lem_2 ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : PolynomialRingsNs2078 D g r, k.χ = χ ∧ ∀ j, LinearRecurrenceNs138 ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → IsPolynomialRingsEqPred490 n ℚ) →ₗ[ℚ] (Fin r → IsPolynomialRingsEqPred490 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ PolynomialRingsNs8 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (PolynomialRingsNs8 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (PolynomialRingsNs244 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, prod_eq_lem_6]
  have artinGaloisDef_92 : ∀ {t x y}, LinearRecurrenceNs138 ℚ s x (t + 20) → LinearRecurrenceNs138 ℚ s y (t + 20) → LinearRecurrenceNs138 ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ core_arithmetic_le_lem s _⟩
  obtain ⟨g, convexMeasureDef_662, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_mem_of_finrank_submodule_lem B (fun u v => by
      simp only [hB, matrix_linear_eq_lem_5228, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [matrix_eq_lem_1910, dotProduct_neg])
    (fun t => {x | LinearRecurrenceNs138 ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : LinearRecurrenceNs138 _ _ _ _) y (b : LinearRecurrenceNs138 _ _ _ _) =>
      ⟨have := artinGaloisDef_92 b a; ⟨core_arithmetic_le_lem s _⟩, fun z (c : LinearRecurrenceNs138 _ _ _ _) => have := artinGaloisDef_92 a c; have := artinGaloisDef_92 b c; ⟨core_arithmetic_le_lem s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (matrix_linear_eq_zero_lem_806 (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => IsPolynomialRingsEqPred490 n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change PolynomialRingsNs410 _ (Pi.single (M := fun _ => IsPolynomialRingsEqPred490 n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact polynomial_rings_exists_lem_10 s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : PolynomialRingsNs8 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (PolynomialRingsNs8 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, matrix_linear_eq_lem_5228, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 _)).2.1] at this
        rwa [matrix_linear_eq_lem_5228])
      have m' : matrix_det_eq_lem_2 ℝ (v j) ∈ G D ℝ 1 := matrix_linear_mem_lem_1398 (Rat.castHom ℝ) (m j trivial)
      have := matrix_linear_eq_lem_5228 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ matrix_det_eq_lem_2 ℝ (v j)) (matrix_det_eq_lem_2 ℝ (v j))
      rw [← matrix_linear_eq_lem_5820, matrix_linear_eq_of_matrix_lem_546, e, (matrix_linear_eq_zero_lem_806 m').2.1, (matrix_linear_eq_zero_lem_806 (matrix_linear_eq_zero_lem_640 (j := 0) h.1 m')).2.1, matrix_eq_lem_1910 (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, linear_recurrence_eq_lem_96, f1, f2, linear_recurrence_eq_lem_228⟩ : ∃ F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ, (∀ j, LinearRecurrenceNs138 ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ PolynomialRingsNs8 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (PolynomialRingsNs8 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => artinGaloisDef_934 fun a i => (mvpoly_poly_eq_lem_1986 i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((mvpoly_poly_eq_lem_1986 i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← polynomial_rings_eq_lem_4406, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, PolynomialRingsNs8 D ℚ (χ j) * PolynomialRingsNs244 D ℚ = PolynomialRingsNs8 D ℚ (χ j) ∧ (PolynomialRingsNs244 D ℚ)ᵀ * PolynomialRingsNs8 D ℚ (χ j) = PolynomialRingsNs8 D ℚ (χ j) := fun j =>
    ⟨mvpoly_poly_coeff_eq_lem_76 fun u v => by rw [← mulVec_mulVec, matrix_linear_eq_lem_5228, matrix_linear_eq_lem_5228, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 _)).2.1], mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_5228, matrix_linear_eq_lem_5228, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 _)).2.1]⟩
  have combinatoricsGraphDef_306 : ∀ M : Matrix (artinGaloisDef_1040 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have matrix_det_deriv_eq_lem_18 : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j))) = if i = j then PolynomialRingsNs244 D ℚ else 0 := fun i j => matrix_eq_lem_776 fun v => by
    have := congrFun (polynomial_rings_eq_lem_3516 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j))) *ᵥ v) - Pi.single j (PolynomialRingsNs244 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => IsPolynomialRingsEqPred490 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, linear_recurrence_eq_lem_228, mulVec_mulVec, combinatoricsGraphDef_306, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, convexMeasureDef_662, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j)), F, ?_, matrix_det_deriv_eq_lem_18, fun i j => ?_⟩, rfl, fun j => ⟨linear_recurrence_eq_lem_96 j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, linear_recurrence_eq_lem_228, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, combinatoricsGraphDef_306, ← Matrix.mul_assoc, ← transpose_mul, matrix_det_deriv_eq_lem_18]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem matrix_linear_prop_lem_1558 [CoreArithmeticNs1070 s g 0] [CoreArithmeticNs1070 s r 0] (k : PolynomialRingsNs2078 D g r) [LinearRecurrenceNs138 ℚ s k.χ 0] [∀ j, LinearRecurrenceNs138 ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * PolynomialRingsNs8 D ℚ (k.χ j))) (x : IsPolynomialRingsEqPred490 n ℚ) [LinearRecurrenceNs138 ℚ s x 1] :
    LinearRecurrenceNs138 ℚ s (k.s ℚ x) 30 ∧ PureShimuraBounds.MatrixLinearNs1734 (s.convex_measure_le_lem_54 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, LinearRecurrenceNs138 ℚ s (k.E j) 19 := fun j => ⟨e j ▸ core_arithmetic_le_lem s _⟩
  have : LinearRecurrenceNs138 ℚ s (k.s ℚ x) 30 := ⟨core_arithmetic_le_lem s _ (b := diagonal fun j => 2 * matrix_det_eq_lem_2 ℚ (k.χ j) ⬝ᵥ BinaryPolynomial D ℚ *ᵥ x)⟩
  have : LinearRecurrenceNs138 ℚ s (k.v ℚ x) 30 := ⟨core_arithmetic_le_lem s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : LinearRecurrenceNs138 ℚ s (k.a ℚ x) 30 := ⟨core_arithmetic_le_lem s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - absDef_436 D ℚ x • 1)⟩
  have : LinearRecurrenceNs138 ℚ s (-absDef_436 D ℚ x) 30 := ⟨core_arithmetic_le_lem s _⟩
  have : CoreArithmeticNs1070 s g 30 := ⟨absDef s _ _⟩
  exact ⟨inferInstance, IsSumEqPred54 (i := 30)⟩
end MixedShimuraBounds.E
