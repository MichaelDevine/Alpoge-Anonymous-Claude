import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart3
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEq
import Proofs.LinearRecurrence.MatrixLinearNs1270Iff44
import Proofs.ArtinGalois.ArtinGaloisNs2478ArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomial Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem matrix_linear_eq_of_matrix_lem_62 {n : ℕ} (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, injDef_100 K (f x) = f' (injDef_100 K x))
    (x : IsPolynomialRingsEqPred490 n K) : coreArithmeticDef_1672 (f.toLinearMap ∘ₗ ρ) K x = f' (coreArithmeticDef_1672 ρ K x) := by
  simp only [coreArithmeticDef_1672, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem closed_eq_of_scheme_lem {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev deriv_eq_lem_18 (K : Type) [CommRing K] := matrixDef_2 (Equiv.refl (ι × Fin 2)) K
theorem matrixDef_316 : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, injDef_100 K i * deriv_eq_lem_18 K x = deriv_eq_lem_18 K x * injDef_100 K i) ∧
    ∀ (c : ℂ) x, (1 + c • injDef_100 ℂ i) * deriv_eq_lem_18 ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], injDef_100 K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ injDef_100 K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), deriv_eq_lem_18 K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [matrix_exists_lem_38, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
structure CoreArithmeticInjNs2 (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  convexMeasureDef_126 : D.CoreArithmeticNs236 U y
  inj : Set.InjOn ρ U
  matrix_linear_le_of_matrix_lem_2 : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  artinGaloisDef_132 : J * J = -1 ∧ (-(injDef_100 ℝ S * J)).PosDef ∧ ∀ x ∈ matrixLinearDef_666 U, J * coreArithmeticDef_1672 ρ ℝ x - coreArithmeticDef_1672 ρ ℝ x * J = (2 : ℝ) • coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • injDef_100 ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => injDef_100 ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x))) p = 0
  mem : ∀ a ∈ matrixLinearDef_666 U, y - a ∈ matrixLinearDef_666 (D.cen U) → J ∈ Algebra.adjoin ℝ {coreArithmeticDef_1672 ρ ℝ a, injDef_100 ℝ i}
theorem CoreArithmeticInjNs2.matrix_linear_exists_of_matrix_lem_28 {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : CoreArithmeticInjNs2 y U ρ i S J) {G : ℕ} (E : MatrixLinearNs2122 S G) :
    ∃ τ, MatrixLinearNs2372.artinGaloisDef_132 τ = E.Ψ ℝ J ∧ CoreArithmeticNs1252 y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := IsConvexMeasureExistsPred2 (by rw [← map_mul, h.artinGaloisDef_132.1, map_neg, map_one]) (E.pos J h.artinGaloisDef_132.2.1)
  have x := matrix_linear_eq_of_matrix_lem_62 ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.convexMeasureDef_126, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.matrix_linear_le_of_matrix_lem_2 a b).1, fun c d => ?_⟩,
    coreArithmeticDef_1672 _ ℝ, matrix_eq_lem_1150 _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.matrix_linear_le_of_matrix_lem_2 a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.artinGaloisDef_132.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.matrix_linear_le_of_matrix_lem_2 a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← closed_eq_of_scheme_lem, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show BinaryPolynomial.ext _ ℝ a = _ from x a, show MatrixLinearNs2372.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : IsSubmoduleEqPred) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) {𝔢 : MatrixLinearNs1520 D.n} (h : CoreArithmeticNs518 y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, MatrixLinearNs2716 S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ CoreArithmeticInjNs2 y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := convex_measure_eq_lem (fun _ => MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 a2) t
  have mvpolyPolyAbsDef_78 : Set.InjOn (coreArithmeticDef_1672 ρ ℂ) (core_arithmetic_le_lem U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((val_fld_3346 D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := sum_eq_lem_32 t.1 d s mvpolyPolyAbsDef_78 w c
  have ce : ∀ a, y - a ∈ matrixLinearDef_666 (D.cen U) → ∀ x ∈ matrixLinearDef_666 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := matrix_linear_iff_lem_1038.1 b x e
    rwa [matrix_eq_lem_1910, neg_eq_zero, matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (core_arithmetic_le_lem_6338 D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := core_arithmetic_eq_lem_140 t.1 d s mvpolyPolyAbsDef_78 p hH a1 (ce a a0)
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hr _ rfl
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := matrixDef_316 (ι := Fin m)
  have matrixLinearDef_510 : ∀ (K : Type) [Field K] [CharZero K] (x : CoreArithmeticNs1920 m ℚ), injDef_100 K (deriv_eq_lem_18 ℚ x) = deriv_eq_lem_18 K (injDef_100 K x) := fun K _ _ =>
    matrix_lt_lem_38 _ _ Rat.cast_zero
  have matrixLinearDef_1328 := matrix_linear_eq_of_matrix_lem_62 ρ _ _ (matrixLinearDef_510 ℝ)
  have matrix_linear_eq_lem_534 : deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ a * aeval (coreArithmeticDef_1672 ρ ℝ a * coreArithmeticDef_1672 ρ ℝ a) r) = deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ a) * aeval (deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ a) * deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have det_deriv_eq_lem_6 := fun x (k : x * coreArithmeticDef_1672 ρ ℝ a = coreArithmeticDef_1672 ρ ℝ a * x) => matrix_linear_eq_of_matrix_lem_648 k r
  generalize coreArithmeticDef_1672 ρ ℝ a * aeval (coreArithmeticDef_1672 ρ ℝ a * coreArithmeticDef_1672 ρ ℝ a) r = j at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 matrix_linear_eq_lem_534 det_deriv_eq_lem_6
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = deriv_eq_lem_18 ℝ j + (1 + deriv_eq_lem_18 ℝ j * deriv_eq_lem_18 ℝ j) * injDef_100 ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := matrix_eq_zero_lem_168 ▸ matrix_linear_eq_lem_8626 (core_arithmetic_le_lem_3670 ℝ j) (by simpa only [map_mul, map_neg] using congrArg (deriv_eq_lem_18 ℝ) mvpolyPolyDef_950)
    (by rw [← matrix_linear_eq_of_matrix_lem_1010, core_arithmetic_le_lem_4728, ← matrix_eq_lem_186 ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ matrixLinearDef_666 U, J * deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ x) - deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ x) * J = (2 : ℝ) • deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ (matrixDef_210 D.L y *ᵥ x)) * J = J * deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ x) := fun x e => by
    have e1 := matrix_linear_mem_of_submodule_lem_232 t.1.2.2 x e
    have e2 := matrix_linear_mem_of_submodule_lem_232 t.1.2.2 _ e1
    have matrix_linear_eq_lem_9940 := matrix_linear_eq_lem_10982 t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := core_arithmetic_eq_lem_9840 _ ⟨e1, x, rfl⟩
    obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := core_arithmetic_eq_lem_9840 _ ⟨e2, _, rfl⟩
    rw [matrix_linear_eq_lem_9940, map_neg] at linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836
    have linear_recurrence_eq_lem_360 := det_deriv_eq_lem_6 _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← artin_galois_mem_lem_696 s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, matrix_linear_eq_lem_9940, add_neg_cancel, map_zero])))
    have := matrix_linear_eq_lem_10144 (j := deriv_eq_lem_18 ℝ j) (K := deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, linear_recurrence_eq_lem_360, map_mul]) (core_arithmetic_le_lem_3670 ℝ _) (core_arithmetic_le_lem_3670 ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, linear_recurrence_eq_lem_228, map_neg]) (by rw [← map_mul, linear_recurrence_eq_lem_836, neg_neg])
    rwa [← matrix_eq_zero_lem_168, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← matrix_linear_mem_lem_246] at this
  have h_eq_hyp_4734 : (injDef_100 ℝ i)ᵀ = -injDef_100 ℝ i := (congrArg (injDef_100 ℝ) core_arithmetic_le_lem_2850).trans (Matrix.map_neg _ Rat.cast_neg _)
  have h_step_hyp_63304 : injDef_100 ℝ i * J = J * injDef_100 ℝ i := by
    have := core_arithmetic_le_lem_3670 ℝ j
    rw [matrix_eq_zero_lem_168]; linear_combination (norm := noncomm_ring) this + (this * deriv_eq_lem_18 ℝ j + deriv_eq_lem_18 ℝ j * this) * injDef_100 ℝ i
  obtain ⟨S, S', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 (insert i (deriv_eq_lem_18 ℚ '' (ρ '' U))) (matrix_eq_lem_86 _ p) sq
    (matrix_eq_zero_lem_168 ▸ matrix_linear_eq_zero_of_matrix_lem_106 (by
      rw [matrix_card_eq_lem_4, ← map_mul, ← map_mul, hH a a1, matrix_linear_mem_lem_246, ← ce a a0 a a1, matrix_linear_eq_zero_lem_986, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [h_eq_hyp_4734, neg_mul, core_arithmetic_le_lem_3670, neg_add_cancel]) (core_arithmetic_le_lem_3670 ℝ _) r matrix_linear_eq_lem_534)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [h_eq_hyp_4734, neg_mul, ← mul_assoc, core_arithmetic_le_lem_3670, mul_assoc, h_step_hyp_63304, mul_assoc, neg_add_cancel]
      · rw [matrixLinearDef_510, injDef_100, ← matrix_linear_eq_lem_9902, ← mul_assoc, matrix_card_eq_lem_4, ← map_mul, hH _ (submodule_iff_lem_144 e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (submodule_iff_lem_144 e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (deriv_eq_lem_18 ℚ '' (ρ '' U)), (injDef_100 ℝ g)ᵀ * injDef_100 ℝ S + injDef_100 ℝ S * injDef_100 ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine matrix_eq_zero_lem_168 ▸ matrix_linear_eq_zero_of_matrix_lem_106 ?_ (k' i (.inl rfl)) (core_arithmetic_le_lem_3670 ℝ _) r matrix_linear_eq_lem_534
      rw [← matrixLinearDef_1328]
      exact (submodule_iff_lem_198 (W := LinearMap.ker ((LinearMap.mulRight ℝ (injDef_100 ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (injDef_100 ℝ S)) ∘ₗ coreArithmeticDef_1672 _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, matrix_linear_eq_lem_9902]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have sumDef_142 : Function.Injective (injDef_100 (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (deriv_eq_lem_18 ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, t, fun x e z f o => ?_,
    fun x e => ⟨polynomialRingsDef_754 _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), core_arithmetic_le_lem_3670 ℚ _, fun z f => ?_⟩, ⟨core_arithmetic_le_lem_4728, polynomialRingsDef_754 _ (.inl rfl)⟩,
    ⟨sq, h_step_hyp_15942, fun x e => by rw [matrixLinearDef_1328, matrixLinearDef_1328, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := mvpolyPolyAbsDef_78 (matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 e)) (matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 f)) (by rw [matrix_eq_lem_1794, matrix_eq_lem_1794, matrix_eq_lem_1150, matrix_eq_lem_1150, matrix_det_inj_eq_lem_4 _ (fun _ => 0) o])
    rw [matrix_eq_lem_1794, matrix_eq_lem_1794] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change deriv_eq_lem_18 ℚ (ρ _) = deriv_eq_lem_18 ℚ (ρ x) * deriv_eq_lem_18 ℚ (ρ z) - deriv_eq_lem_18 ℚ (ρ z) * deriv_eq_lem_18 ℚ (ρ x)
    rw [← map_mul (deriv_eq_lem_18 ℚ), ← map_mul (deriv_eq_lem_18 ℚ), ← map_sub]
    have := artin_galois_mem_lem_696 s (submodule_iff_lem_144 e) (submodule_iff_lem_144 f)
    rw [matrix_linear_eq_lem_6016, matrix_linear_eq_lem_9902, matrix_linear_eq_lem_9902, matrix_linear_eq_lem_9902, ← matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_of_matrix_lem_1010, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [sumDef_142 this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' core_arithmetic_le_lem U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (core_arithmetic_le_lem_3792 (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← closed_eq_of_scheme_lem, ← closed_eq_of_scheme_lem]
      congr 3; ext1 x
      exact ((matrixLinearDef_510 ℂ _).trans (congrArg _ ((congrArg _ (matrix_eq_lem_1794 _)).trans (matrix_eq_lem_1150 ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← closed_eq_of_scheme_lem]
    simp only [g, l _ (matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (abs_eq_lem_542 t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [matrix_eq_lem_1636, matrix_eq_lem_1910, matrix_linear_eq_lem_7996, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {deriv_eq_lem_18 ℝ (coreArithmeticDef_1672 ρ ℝ a'), injDef_100 ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [matrixLinearDef_1328, matrix_eq_zero_lem_168, matrix_linear_eq_lem_534]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem log_le_lem (w : IsSubmoduleEqPred) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) : MatrixLinearNs986 := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, p⟩ := pre w a2 core_arithmetic_le_lem_6338 val_fld_3346 h
    obtain ⟨E, -⟩ := IsCoreArithmeticEqPred10 S S' matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
    obtain ⟨τ, -, u⟩ := p.matrix_linear_exists_of_matrix_lem_28 E
    obtain ⟨r, c⟩ := matrix_linear_eq_lem_3254 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end PureShimura.MatrixLinearNs1270
