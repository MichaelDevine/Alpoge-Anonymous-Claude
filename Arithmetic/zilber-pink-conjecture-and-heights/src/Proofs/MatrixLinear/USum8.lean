import Proofs.MatrixLinear.UFinrankExists70

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Complex PureShimura.L PureShimura.Lie
variable {n m r : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {J : IsPolynomialRingsEqPred490 n ℝ} {J' : IsPolynomialRingsEqPred490 m ℝ} {E : CoreArithmeticNs2402}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : MatrixLinearNs1520 n}

theorem sumDef_8 (σ : ℂ ≃+* ℂ) (v : IsPolynomialRingsEqPred490 n ℂ) : σ ∘ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ v) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [mvpolyPolyMvpolyDef_106, mulVec, dotProduct]
theorem matrix_linear_le_lem_32 (v : IsPolynomialRingsEqPred490 n ℂ) : star (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ v) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ star v := funext fun i => by simp [mvpolyPolyMvpolyDef_106, mulVec, dotProduct]
theorem submodule_mem_lem_272 {R : Type} [Field R] [CharZero R] : Submodule.span R (polynomialRingsDef_1212 R '' (U.map α.mulVecLin : MatrixLinearNs1520 m)) =
    (Submodule.span R (polynomialRingsDef_1212 R '' U)).map (mvpolyPolyMvpolyDef_106 R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, matrix_linear_eq_of_matrix_lem_294]
theorem ideal_prime_surj_exists_lem (P : MatrixLinearNs946 L J E A U) (h : MatrixLinearNs2806 L L' α) (matrix_eq_zero_lem_168 : submoduleMatrixMatrixDef_2 α * ad L ℝ J = ad L' ℝ J' * submoduleMatrixMatrixDef_2 α) (ne : ∀ i, mvpolyPolyMvpolyDef_106 ℂ α *ᵥ P.e i ≠ 0)
    {U' : MatrixLinearNs1520 m} (e : U.map α.mulVecLin = U') : ∃ P' : MatrixLinearNs946 L' J' E A U', P'.μ = P.μ ∧ (P.Full → P'.Full) := by
  subst e
  have b : ∀ x y, matrix_linear_le_of_matrix_lem_2 L' ℂ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ x) (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ y) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ matrix_linear_le_of_matrix_lem_2 L ℂ x y := fun x y => ((h.matrix_det_eq_lem_2 ℂ).matrix_linear_le_of_matrix_lem_2 x y).symm
  have j : ∀ y, matrix_linear_le_of_matrix_lem_2 L' ℂ (mvpoly_poly_eq_lem_10 J') (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ y) = mvpolyPolyMvpolyDef_106 ℂ α *ᵥ matrix_linear_le_of_matrix_lem_2 L ℂ (mvpoly_poly_eq_lem_10 J) y := fun y => by
    have q : mvpolyPolyMvpolyDef_106 ℂ α = (submoduleMatrixMatrixDef_2 α).map ofRealHom := Matrix.ext fun _ _ => by simp [mvpolyPolyMvpolyDef_106, submoduleMatrixMatrixDef_2]
    have := congrArg (fun M => M.map ofRealHom) matrix_eq_zero_lem_168
    simp only [Matrix.map_mul, ← q] at this
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, matrix_eq_lem_400, matrix_eq_lem_400]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : IsPolynomialRingsEqPred490 n ℂ, (∀ k, v k ∈ E) → ∀ k, (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (mvpolyPolyMvpolyDef_106 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => mvpolyPolyMvpolyDef_106 ℂ α *ᵥ P.e i, fun i => mvpolyPolyMvpolyDef_106 ℂ α *ᵥ P.f i, P.c, P.μ, P.matrix_linear_le_lem_378, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [matrix_linear_le_lem_32, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [sumDef_8, j, P.matrix_linear_eq_lem_5466, mulVec_smul]
  · rw [b, b, sumDef_8, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (submodule_mem_lem_272 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (sumDef_8 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (sumDef_8 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [sumDef_8, b]
    exact P.polyIdealPrimeDef _ (c W a) u σ k l
  · simp only [sumDef_8, b, a k l, mulVec_zero, and_self]

namespace MatrixLinearNs1132
variable (P : MatrixLinearNs946 L J E A U)
include P
theorem core_arithmetic_prop_lem_12 : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (polynomialRingsDef_1212 ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (polynomialRingsDef_1212 ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_2538, matrix_linear_eq_of_matrix_lem_294] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (matrix_linear_mem_of_submodule_lem_112.1 this φ)
theorem polynomial_rings_exists_lem {β : CoreArithmeticNs1920 n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : mvpolyPolyMvpolyDef_106 ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (mvpolyPolyMvpolyDef_106 ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (matrix_linear_eq_of_matrix_lem_294 β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem matrix_linear_ne_zero_of_matrix_lem_2 (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : matrix_linear_le_of_matrix_lem_2 L ℂ (mvpoly_poly_eq_lem_10 J) (star (σ ∘ P.e i)) = star (matrix_linear_le_of_matrix_lem_2 L ℂ (mvpoly_poly_eq_lem_10 J) (σ ∘ P.e i)) := funext fun k => by
    simp [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_400, mulVec, dotProduct]
  rw [P.matrix_linear_eq_lem_5466, star_smul, ← e, P.matrix_linear_eq_lem_5466] at s
  have := smul_left_injective ℂ (matrix_linear_ne_zero_of_matrix_lem_2 P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end MatrixLinearNs1132
theorem matrix_linear_exists_lem_1004 (P : MatrixLinearNs946 L J E A ⊤) (a : J ∈ matrix_linear_nonempty_lem_12 L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (mvpoly_poly_eq_lem_10 J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_128, u, v, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.matrix_linear_eq_lem_5466 σ i).trans (by simp [h])⟩
  have z : mvpoly_poly_eq_lem_10 J = 0 := matrix_linear_eq_zero_lem_210 a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end PureShimura.Top.U
