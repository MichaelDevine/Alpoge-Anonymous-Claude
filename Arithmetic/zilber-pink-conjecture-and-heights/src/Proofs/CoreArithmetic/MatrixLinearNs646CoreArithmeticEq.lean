import Proofs.MatrixLinear.MatrixLinearNs646PrimeEq202

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs646
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.MatrixLinearNs832.Q (matrix_linear_iff_lem_1012 core_arithmetic_ne_zero_lem_468 card_prod_zmod_mem_lem card_sum_le_lem_134 core_arithmetic_eq_lem_6782 core_arithmetic_exists_lem_942 matrix_linear_ne_zero_lem_240)
open PureShimura.LT.A (B artin_galois_eq_lem_5694 IsAbsPropPred2 coreArithmeticDef_2886 matrix_eq_lem_372)
open PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 (submodule_le_lem_38)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_linear_eq_of_matrix_lem_974 matrix_inj_eq_lem_4 core_arithmetic_exists_lem_184 CoreArithmeticNs3214 matrixLinearDef_1564 core_arithmetic_eq_lem_21510 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 core_arithmetic_dvd_lem_190)
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear coeff_deg_sum_mem_lem IsSumEqZeroPred4 IsArtinGaloisExistsPred334 ArtinGaloisNs1938)
open PureShimura.Top.MatrixLinearNs2288 (matrix_linear_eq_of_inj_lem_58 matrix_linear_eq_zero_of_inj_lem_4 inj_eq_zero_lem_12 submodule_matrix_iff_lem_26 matrix_linear_eq_lem_5110)

variable {N M d j p : ℕ} {D D₁ : PolynomialRingsNs280} {c z : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 U : MatrixLinearNs1520 D.n} {h_step_hyp_8978 : MatrixLinearNs1520 D₁.n} {φ : CombinatoricsGraphNs978 D.n D₁.n ℤ} {v : CoreArithmeticNs226 p}
theorem core_arithmetic_eq_lem_17296 {m n : ℕ} (hp : p.Prime) (h : m ≤ n) (a : M ∈ IsSumEqZeroPred4 n p) : M ∈ IsSumEqZeroPred4 m p := ⟨a.1, fun l b e k => a.2 l b e (by
  have := Fact.mk b
  rw [card_GL_field, ZMod.card, hp.dvd_mul] at k ⊢
  refine k.imp_right fun k => ?_
  obtain ⟨i, -, k⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (k.mul_right (l ^ r)).trans ?_
  rw [Nat.sub_mul, ← pow_add, ← pow_add]
  exact Finset.dvd_prod_of_mem (fun i : Fin (m + r) => l ^ (m + r) - l ^ (i : ℕ)) (Finset.mem_univ (i.addNat r)))⟩
theorem core_arithmetic_iff_lem_720 {O : Subring ℂ} {a : ℂ} : a ∈ (matrixLinearDef_1376 O N).I ↔ ∃ w ∈ O, a = N * w := exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem prime_coprime_mem_lem {O : Subring ℂ} (h : M ∣ N) : (N : ℂ) ∈ (matrixLinearDef_1376 O M).I := let ⟨r, e⟩ := h; core_arithmetic_iff_lem_720.2 ⟨r, natCast_mem _ r, by simp [e]⟩
theorem core_arithmetic_mem_of_prime_coprime_lem (J : MatrixLinearNs2632) (e : J.O = v.V.toSubring) (hp : p.Prime) (h : d.Coprime p) {a : ℂ} (k : d * a ∈ J.I) : a ∈ J.I := by
  have u := prime_val_mem_of_coprime_lem (v := v) hp h
  have := J.mul (d : ℂ)⁻¹ (e ▸ (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one])) _ k
  rwa [inv_mul_cancel_left₀ fun z => by simp [z] at u] at this
theorem core_arithmetic_eq_zero_lem_868 {a} {y} (h : CoreArithmeticNs3214 D y (submoduleDef_248 a)) : D.artinGaloisDef_152 y *ᵥ IsAbsPropPred2 a = 0 :=
  matrix_linear_eq_lem_1700 a ▸ (LT.A.inj_eq_lem_266 y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a))).symm.trans ((congrArg mvpoly_poly_eq_lem_10 h).trans (funext fun _ => Complex.ofReal_zero))
theorem core_arithmetic_eq_lem_18064 (y : IsPolynomialRingsEqPred490 D.n ℝ) (ω ω' : ℂ) : 1 + (ω - 1) • D.pm y + (ω' - 1) • D.mvpoly_poly_coeff_ne_zero_lem y =
    1 + (Complex.I * (ω - ω') / 2) • D.artinGaloisDef_152 y + (1 - (ω + ω') / 2) • D.artinGaloisDef_152 y ^ 2 := by
  rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem]; match_scalars <;> ring

section
variable (l : MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z)
include l
theorem IsSuppAbsLePred : ∃ ψ : CombinatoricsGraphNs978 D₁.n D.n ℤ, ψ * φ = 1 ∧ ∀ x ∈ U, matrixMatrixDef_106 φ *ᵥ matrixMatrixDef_106 ψ *ᵥ x = x := by
  obtain ⟨P, hP⟩ := complex_analytic_eq_lem_252 U
  choose x hx using fun j => (l.mvpoly_poly_le_of_submodule_lem.2.2 (P *ᵥ Pi.single j 1)).1 (matrix_linear_eq_of_matrix_lem_974 P _ ▸ (hP _).1)
  have e : φ * of (fun i j => x j i) = P := ext_of_mulVec_single fun j => by rw [hx, ← mulVec_mulVec, mulVec_single_one]; rfl
  refine ⟨of fun i j => x j i, matrix_linear_eq_of_inj_lem_58 l.mvpoly_poly_le_of_submodule_lem.2.1 ?_, fun y u => by rw [mulVec_mulVec, ← matrix_eq_lem_1324, e, (hP y).2 u]⟩
  rw [← Matrix.mul_assoc, e, Matrix.mul_one]
  exact ext_iff_mulVec.2 fun a => matrix_inj_eq_lem_4 (by rw [← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_974 P]; exact (hP _).2 ((l.mvpoly_poly_le_of_submodule_lem.2.2 _).2 ⟨a, rfl⟩))
theorem core_arithmetic_eq_zero_lem_52 {x} (h : coreArithmeticDef_2886 φ *ᵥ x = 0) : x = 0 := by
  obtain ⟨ψ, e, -⟩ := IsSuppAbsLePred l
  rw [← one_mulVec x, ← Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one, ← e]
  exact (congrArg (· *ᵥ x) (matrix_eq_lem_2550 ψ φ)).trans (by rw [← mulVec_mulVec, h, mulVec_zero])
theorem convexMeasureDef_38 (x) : matrixMatrixDef_106 φ *ᵥ x ∈ U := (matrix_linear_eq_lem_5110 l.mvpoly_poly_le_of_submodule_lem.2.2).ge ⟨x, trivial, rfl⟩
theorem matrix_linear_exists_lem_198 : c = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ D₁.y₀ + z := (submodule_matrix_iff_lem_26 φ).symm ▸ l.pt.1
theorem cont_eq_lem_14 (y) : D.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ y + z) * coreArithmeticDef_2886 φ = coreArithmeticDef_2886 φ * D₁.artinGaloisDef_152 y := by
  have := congrArg (·.map Complex.ofRealHom) (matrix_eq_lem_190 l.mvpoly_poly_le_of_submodule_lem.1 y)
  simp only [Matrix.map_mul] at this
  rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_eq_lem_400, show coreArithmeticDef_2886 φ = (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [coreArithmeticDef_2886, submoduleMatrixMatrixDef_2]]
  exact this
theorem matrixSumDef_6 : D.artinGaloisDef_152 c * coreArithmeticDef_2886 φ = coreArithmeticDef_2886 φ * D₁.artinGaloisDef_152 D₁.y₀ := (congrArg (D.artinGaloisDef_152 · * coreArithmeticDef_2886 φ) (matrix_linear_exists_lem_198 l)).trans (cont_eq_lem_14 l _)
theorem matrixDef_4 {ψ : CombinatoricsGraphNs978 D₁.n D.n ℤ} (h2 : ∀ x ∈ U, matrixMatrixDef_106 φ *ᵥ matrixMatrixDef_106 ψ *ᵥ x = x) {α} (h : D.Hom D α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a) :
    α * matrixMatrixDef_106 φ = matrixMatrixDef_106 φ * (matrixMatrixDef_106 ψ * α * matrixMatrixDef_106 φ) ∧ D₁.Hom D₁ (matrixMatrixDef_106 ψ * α * matrixMatrixDef_106 φ) := by
  have e : α * matrixMatrixDef_106 φ = matrixMatrixDef_106 φ * (matrixMatrixDef_106 ψ * α * matrixMatrixDef_106 φ) := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec]; exact (h2 _ (abs_ne_zero_lem_140 l.one.2.1 l.one.2.2.2.1 h.1 f (convexMeasureDef_38 l x))).symm
  generalize matrixMatrixDef_106 ψ * α * matrixMatrixDef_106 φ = β at e ⊢
  have iq := matrix_linear_eq_zero_of_inj_lem_4 l.mvpoly_poly_le_of_submodule_lem.2.1
  have lie : ∀ x, matrixMatrixDef_106 φ * ad D₁.L ℚ x = ad D.L ℚ (matrixMatrixDef_106 φ *ᵥ x) * matrixMatrixDef_106 φ := l.mvpoly_poly_le_of_submodule_lem.1.lie
  refine ⟨e, fun x => matrix_linear_eq_of_inj_lem_58 (φ := matrixMatrixDef_106 φ) (LinearMap.ker_eq_bot.1 iq) ?_, fun y u => ?_⟩
  · rw [← Matrix.mul_assoc (matrixMatrixDef_106 φ) β, ← e, Matrix.mul_assoc α, lie, ← Matrix.mul_assoc α, h.1, ← Matrix.mul_assoc (matrixMatrixDef_106 φ), lie,
      Matrix.mul_assoc, Matrix.mul_assoc, e, mulVec_mulVec, mulVec_mulVec, e]
  have hasDerivDef_8 : z ∈ matrixLinearDef_666 𝔱 := (add_mem_cancel_left (matrix_linear_iff_lem_238.2 (l.tor.le.trans inf_le_right)
    ((submodule_mem_lem_98 _).ge ⟨_, l.one.1.1.1.2.2, rfl⟩))).1 ((matrix_linear_exists_lem_198 l).subst (motive := (· ∈ matrixLinearDef_666 𝔱)) l.one.2.1.1.2.2)
  have az : submoduleMatrixMatrixDef_2 α *ᵥ z = z :=
    submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 α).mulVecLin .id).2 (fun a o => (matrix_eq_lem_1592 α a).trans (congrArg _ (f a o))) hasDerivDef_8
  have k : submoduleMatrixMatrixDef_2 α *ᵥ (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ y + z) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ submoduleMatrixMatrixDef_2 β *ᵥ y + z := by
    rw [mulVec_add, az, mulVec_mulVec, ← matrix_eq_lem_2850, e, matrix_eq_lem_2850, ← mulVec_mulVec]
  obtain ⟨y', u', q⟩ := l.pt.2.le (show submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ submoduleMatrixMatrixDef_2 β *ᵥ y + z ∈ D.submoduleAbsDef U c from ⟨k ▸ h.2 _ (l.mvpoly_poly_le_of_submodule_lem.1.mem y u), by
    rw [congrArg (_ - ·) (matrix_linear_exists_lem_198 l), add_sub_add_right_eq_sub, ← mulVec_sub]
    exact submodule_matrix_iff_lem_6.1 (matrix_linear_iff_lem_238.2 (fun x _ => convexMeasureDef_38 l x) matrix_linear_mem_lem_2534)⟩)
  rw [← submodule_matrix_iff_lem_26] at q
  exact (inj_eq_zero_lem_12 iq (add_right_cancel q)).subst (motive := (· ∈ D₁.X)) u'
theorem tensor_liouville_le_lem_2 {δ : CoreArithmeticNs1920 D.n ℚ} (t : SchemesCurvesNs588 v c 𝔱 δ) : ∃ δ₁ : CoreArithmeticNs1920 D₁.n ℚ, SchemesCurvesNs588 v D₁.y₀ h_step_hyp_8978 δ₁ ∧ δ * matrixMatrixDef_106 φ = matrixMatrixDef_106 φ * δ₁ := by
  obtain ⟨ψ, h1, h2⟩ := IsSuppAbsLePred l
  obtain ⟨⟨j, ideal_zmod_eventually_lem, hm, β, hb, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, deriv_norm_integral_le_lem_2⟩, f, ⟨k, A, e⟩, ty⟩ := t
  obtain ⟨a1, a2⟩ := matrixDef_4 l h2 hm f
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrixDef_4 l h2 hb fun a u => (congrArg (β *ᵥ ·) (f a u)).symm.trans (by rw [mulVec_mulVec, core_arithmetic_le_lem_4728, one_mulVec])
  have witt_subspace_eq_lem_336 : matrixMatrixDef_106 ψ * matrixMatrixDef_106 φ = 1 := by rw [← matrix_eq_lem_1324, h1]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have sc : ∀ X : CoreArithmeticNs1920 D.n ℚ, (∀ i k, ((p ^ j : ℕ) * X i k).den = 1) → ∀ i k, ((p ^ j : ℕ) * (matrixMatrixDef_106 ψ * X * matrixMatrixDef_106 φ) i k).den = 1 :=
    fun X h => let ⟨A, e⟩ := matrix_linear_iff_lem_1012.1 h; matrix_linear_iff_lem_1012.2 ⟨ψ * A * φ, by rw [matrix_eq_lem_1324, matrix_eq_lem_1324, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  refine ⟨_, ⟨⟨j, ideal_zmod_eventually_lem, a2, _, polynomial_rings_eq_lem_4406, by rw [Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← Matrix.mul_assoc β, core_arithmetic_le_lem_4728, Matrix.one_mul, witt_subspace_eq_lem_336],
    by rw [Matrix.mul_assoc, ← mvpoly_poly_eq_lem_1986, Matrix.mul_assoc, ← Matrix.mul_assoc δ, core_arithmetic_le_lem_2850, Matrix.one_mul, witt_subspace_eq_lem_336],
    fun i k => ⟨sc δ (fun i k => (deriv_norm_integral_le_lem_2 i k).1) i k, sc β (fun i k => (deriv_norm_integral_le_lem_2 k i).2) k i⟩⟩, fun a u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, f (matrixMatrixDef_106 φ *ᵥ a) (l.tor.le ⟨a, u, rfl⟩).2, mulVec_mulVec, witt_subspace_eq_lem_336, one_mulVec],
    ⟨k, ψ * A * φ, ?_⟩, fun x r s x0 w w' => ty (coreArithmeticDef_2886 φ *ᵥ x) r s (mt (core_arithmetic_eq_zero_lem_52 l) x0) ?_ ?_⟩, a1⟩
  · show _ = _ • matrixMatrixDef_106 _
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, ← Matrix.smul_mul, ← Matrix.mul_smul, ← show _ = _ • matrixMatrixDef_106 A from e, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, witt_subspace_eq_lem_336]
  · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec] at w ⊢
    rw [← mulVec_smul (coreArithmeticDef_2886 φ), ← w, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (_ • · *ᵥ x) (matrixSumDef_6 l)
  · rw [← mulVec_smul, ← w', mulVec_mulVec, mulVec_mulVec, mvpoly_poly_eq_lem_1066 a1]
theorem ideal_prime_eq_zero_lem (J : MatrixLinearNs2632) (hN : (N : ℂ) ∈ J.I) {g : CoreArithmeticNs1920 D.n ℂ} {g₁ : CoreArithmeticNs1920 D₁.n ℂ} {u : CoreArithmeticNs1920 D.n ℤ} {u₁ : CoreArithmeticNs1920 D₁.n ℤ} (e : g * coreArithmeticDef_2886 φ = coreArithmeticDef_2886 φ * g₁)
    (cg : MatrixLinearNs774 N (u * φ) (φ * u₁)) {x : IsPolynomialRingsEqPred490 D.n ℂ} (a : x ∈ core_arithmetic_le_lem U) (o : ∀ i, x i ∈ J.O) 
    (k : ∀ x₁ : IsPolynomialRingsEqPred490 D₁.n ℂ, (∀ i, x₁ i ∈ J.O) → coreArithmeticDef_2886 φ *ᵥ x₁ = x → ∀ i, ((g₁ - coreArithmeticDef_2886 u₁) *ᵥ x₁) i ∈ J.I) (i) :
    ((g - coreArithmeticDef_2886 u) *ᵥ x) i ∈ J.I := by
  obtain ⟨ψ, -, h⟩ := IsSuppAbsLePred l
  have q : coreArithmeticDef_2886 φ *ᵥ coreArithmeticDef_2886 ψ *ᵥ x = x := submodule_le_lem_38 (V := LinearMap.eqLocus ((coreArithmeticDef_2886 φ).mulVecLin ∘ₗ (coreArithmeticDef_2886 ψ).mulVecLin) .id).2 (fun a u =>
    ((LT.A.matrix_eq_lem_2252 φ _).trans (congrArg _ (LT.A.matrix_eq_lem_2252 ψ a))).symm.trans (congrArg _ (h a u))) a
  have matrix_linear_le_lem_2040 := J.coreArithmeticDef_730 (J.matrix_linear_mem_lem_1936 ψ) o
  generalize coreArithmeticDef_2886 ψ *ᵥ x = y at q matrix_linear_le_lem_2040
  subst q
  rw [show (g - coreArithmeticDef_2886 u) *ᵥ coreArithmeticDef_2886 φ *ᵥ y = coreArithmeticDef_2886 φ *ᵥ (g₁ - coreArithmeticDef_2886 u₁) *ᵥ y - (coreArithmeticDef_2886 (u * φ) - coreArithmeticDef_2886 (φ * u₁)) *ᵥ y by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, matrix_eq_lem_2550, matrix_eq_lem_2550, Matrix.sub_mul, Matrix.mul_sub, e, sub_sub_sub_cancel_right]]
  exact sub_mem (J.sum_mem_lem_736 (J.matrix_linear_mem_lem_1936 φ) (k y matrix_linear_le_lem_2040 rfl) i) (J.matrixLinearDef_28 (J.polynomial_rings_eq_lem_78 hN cg) matrix_linear_le_lem_2040 i)
theorem core_arithmetic_prop_lem_270 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) (pc : MatrixLinearNs806.TensorLiouvilleNs122) {C : D.LinearRecurrenceNs6} {C₁ : D₁.LinearRecurrenceNs6} {σ u u₁} (m₁ : C₁.SchemesCurvesNs244 σ D₁.y₀ D₁.y₀ u₁)
    (m : C.SchemesCurvesNs244 σ c c u) (hN : 0 < N) : MatrixLinearNs774 N (u N * φ) (φ * u₁ N) := fun i k => by
  obtain ⟨b, A, -, e, h, h'⟩ := matrix_linear_mem_lem_14 core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 (pc D₁ D C₁ C) ((matrix_linear_exists_lem_198 l).symm.subst (motive := MatrixLinearNs806.PolynomialRingsNs756 D₁ D ⊤ (matrixMatrixDef_106 φ) D₁.y₀)
    (lin_indep_eq_lem_48 l.mvpoly_poly_le_of_submodule_lem.1 l.one.1.2.1)) m₁ m hN (a := Pi.single k 1) trivial (matrix_linear_eq_of_matrix_lem_974 φ _)
  obtain rfl := matrix_inj_eq_lem_4 (e.trans (matrix_linear_eq_of_matrix_lem_974 φ b).symm)
  have := dvd_sub (h' i) (witt_subspace_ne_zero_lem_262 φ h i)
  rwa [← Pi.sub_apply, mulVec_sub, sub_sub_sub_cancel_right, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_single_one] at this
end

theorem prime_coprime_iff_lem : LinearRecurrenceNs142 D 1 := ⟨one_mul _, fun x => by simp⟩
variable (hp : p.Prime) (b : ContainsSpecialLinear D c 𝔱) (G : GeneralPosition c 𝔱 d) (dp : d.Coprime p) {C : D.LinearRecurrenceNs6} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
  (m : C.SchemesCurvesNs244 σ c c u)
include hp b G dp m
theorem complex_analytic_eq_lem_432 {E} (ce : LinearRecurrenceNs142 D E) (kl : ∀ x, IsAbsIffPred30 D x ↔ E *ᵥ x = x) (sumZmodDef_10 : ∀ i j, E i j ∈ v.V) {δ : CoreArithmeticNs1920 D.n ℚ} (hm : MatrixLinearNs2814 D.L δ)
    (fx : ∀ a, CoreArithmeticNs3214 D c a → coeff_deg_sum_mem_lem δ *ᵥ LT.A.coeff_deg_sum_mem_lem a = LT.A.coeff_deg_sum_mem_lem a) (M0 : 0 < M * d) (h : ∀ U, IsFinrankEqZeroPred c 𝔱 U → ∃ (D₁ : PolynomialRingsNs280) (h_step_hyp_8978 : _)
      (φ : CombinatoricsGraphNs978 D.n D₁.n ℤ) (z : _) (δ₁ : CoreArithmeticNs1920 D₁.n ℚ) (u₁ : CoreArithmeticNs1920 D₁.n ℤ),
      MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z ∧ δ * matrixMatrixDef_106 φ = matrixMatrixDef_106 φ * δ₁ ∧ MatrixLinearNs774 (M * d * p ^ j) (u (M * d * p ^ j) * φ) (φ * u₁) ∧ CoreArithmeticNs3388 v (M * d) j δ₁ (matrixMatrixDef_106 u₁)) :
    CoreArithmeticNs3388 v M j δ (matrixMatrixDef_106 (u (M * p ^ j))) := by
  have MatrixLinearNs996 := mul_pos M0 (pow_pos hp.pos j)
  have wf := (C.wf _ _ _ _ m).2.2.2.2 _ MatrixLinearNs996
  have hc : MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem δ) := Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ hm
  have co := matrix_eq_lem_450 (core_arithmetic_ne_zero_lem_468 m (M * p ^ j) _ MatrixLinearNs996 ⟨d, mul_right_comm _ _ _⟩)
  have fx' : ∀ a, (∀ y ∈ D.X, CoreArithmeticNs3214 D y (submoduleDef_248 a)) → coeff_deg_sum_mem_lem δ *ᵥ IsAbsPropPred2 a = IsAbsPropPred2 a := fun a r => matrix_linear_eq_lem_1700 a ▸ fx _ (r c b.1.1)
  refine ⟨(matrix_linear_iff_lem_632 hp.ne_zero).2 fun i k => ?_, fun x o r i => ?_⟩
  · have n := prime_coprime_mem_lem (O := deriv_coeff_abs_mem_lem p) (Dvd.intro (p ^ j) (rfl (a := M * d * p ^ j)))
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := core_arithmetic_iff_lem_720.1 (matrix_linear_prop_of_matrix_lem _ b G n wf hc prime_coprime_iff_lem (matrix_linear_lt_lem_400 _)
      (fun a r => ⟨one_mulVec _, fx' a r⟩) (fun U r x a o _ => by
        obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
        exact ideal_prime_eq_zero_lem l _ n (mvpoly_poly_eq_lem_1066 e) cg a o fun x₁ o₁ _ => MatrixLinearNs2632.matrixLinearDef_28 _ (matrix_dvd_lem_16 _ ▸ (matrix_linear_iff_lem_632 hp.ne_zero).1 s.1) o₁) i k)
    rw [mul_one, Nat.cast_mul, mul_comm _ (d : ℂ), mul_assoc (d : ℂ), mul_right_inj' (Nat.cast_ne_zero.2 (pos_of_mul_pos_right M0
      M.zero_le).ne')] at complexAnalyticDef_38
    have := add_mem (core_arithmetic_iff_lem_720.2 ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩) (MatrixLinearNs2632.polynomial_rings_eq_lem_78 _ (prime_coprime_mem_lem (Dvd.intro _ rfl)) co i k)
    rwa [← Matrix.add_apply, sub_add_sub_cancel, ← matrix_dvd_lem_16] at this
  have n := prime_coprime_mem_lem (O := v.V.toSubring) (Dvd.intro_left (M * d) (rfl (a := M * d * p ^ j)))
  have := add_mem (MatrixLinearNs2632.matrixLinearDef_28 _ (fun i k => core_arithmetic_mem_of_prime_coprime_lem _ rfl hp dp (matrix_linear_prop_of_matrix_lem _ b G n wf hc ce sumZmodDef_10
    (fun a r => ⟨(kl _).1 fun y t => core_arithmetic_eq_zero_lem_868 (r y t), fx' a r⟩) (fun U r x a o q => by
      obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
      refine ideal_prime_eq_zero_lem l _ n (mvpoly_poly_eq_lem_1066 e) cg a o fun x₁ o₁ t i => core_arithmetic_iff_lem_720.2 ?_
      rw [← matrix_dvd_lem_16, ← matrix_eq_lem_2004, Nat.cast_pow]
      exact s.2 x₁ o₁ (fun y w => core_arithmetic_eq_zero_lem_52 l (by
        rw [mulVec_mulVec, ← cont_eq_lem_14 l, ← mulVec_mulVec, t, (kl x).2 q _ (l.mvpoly_poly_le_of_submodule_lem.1.mem y w)])) i) i k)) o i)
    (MatrixLinearNs2632.matrixLinearDef_28 _ (MatrixLinearNs2632.polynomial_rings_eq_lem_78 _ (prime_coprime_mem_lem (Dvd.intro_left _ rfl)) co) o i)
  rw [← mulVec_mulVec, (kl x).1 r, ← Pi.add_apply, ← add_mulVec, sub_add_sub_cancel, core_arithmetic_iff_lem_720, Nat.cast_pow, ← matrix_dvd_lem_16] at this
  exact (matrix_eq_lem_2004 _ _).symm ▸ this
theorem mvpolyPolyDef_182 {ω ω' : ℂ} (e : ω * ω' = 1) (h : ∀ U, IsFinrankEqZeroPred c 𝔱 U → ∃ (D₁ : PolynomialRingsNs280) (h_step_hyp_8978 : _) (φ : CombinatoricsGraphNs978 D.n D₁.n ℤ) (z : _) (u₁ : CoreArithmeticNs1920 D₁.n ℤ),
      MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z ∧ MatrixLinearNs774 p (u p * φ) (φ * u₁) ∧
      ∀ i j, v.V.valuation ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 u₁) - (1 + (ω - 1) • D₁.pm D₁.y₀ + (ω' - 1) • D₁.mvpoly_poly_coeff_ne_zero_lem D₁.y₀) : CoreArithmeticNs1920 D₁.n ℂ) i j) < 1) (i k) :
    v.V.valuation ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u p)) - (1 + (ω - 1) • D.pm c + (ω' - 1) • D.mvpoly_poly_coeff_ne_zero_lem c)) i k) < 1 := by
  have matrix_linear_eq_lem_2540 : ∀ {n : ℕ} (A : CoreArithmeticNs1920 n ℤ) (X : CoreArithmeticNs1920 n ℂ) i j, v.V.valuation ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) - X) i j) < 1 ↔ (X - coreArithmeticDef_2886 A) i j ∈ (IsMatrixLinearLePred76 v.V).I :=
    fun A X i j => by rw [matrix_dvd_lem_16, Matrix.sub_apply, v.V.valuation.map_sub_swap]; rfl
  simp only [core_arithmetic_eq_lem_18064, matrix_linear_eq_lem_2540] at h ⊢
  have := core_arithmetic_mem_of_prime_coprime_lem (IsMatrixLinearLePred76 v.V) rfl hp dp (matrix_linear_prop_of_matrix_lem (IsMatrixLinearLePred76 v.V) b G v.lt ((C.wf _ _ _ _ m).2.2.2.2 _ hp.pos)
    (IsAbsExistsPred256 (matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ b.1.1)) (a := Complex.I * (ω - ω') / 2) (b := 1 - (ω + ω') / 2)
      (by linear_combination e + (ω - ω') ^ 2 / 4 * Complex.I_sq)) prime_coprime_iff_lem (matrix_linear_lt_lem_400 _) (fun a r => ⟨one_mulVec _, by
        have : ad D.L ℂ (mvpoly_poly_eq_lem_10 c) *ᵥ IsAbsPropPred2 a = 0 := core_arithmetic_eq_zero_lem_868 (r c b.1.1)
        simp only [add_mulVec, smul_mulVec, one_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]⟩)
    (fun U r x a o _ => by
      obtain ⟨D₁, _, φ, _, _, l, cg, s⟩ := h U r
      have q : ad D.L ℂ (mvpoly_poly_eq_lem_10 c) * coreArithmeticDef_2886 φ = _ := matrixSumDef_6 l
      refine ideal_prime_eq_zero_lem l (IsMatrixLinearLePred76 v.V) v.lt ?_ cg a o fun x₁ o₁ _ => MatrixLinearNs2632.matrixLinearDef_28 (IsMatrixLinearLePred76 v.V) s o₁
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, q]
      rw [← Matrix.mul_assoc (ad D.L ℂ _), q, Matrix.mul_assoc]) i k)
  rwa [mul_one] at this

omit hp b G dp m
theorem combinatorics_graph_prop_of_card_norm_lem : IsArtinGaloisEqPred1008 := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 - sub rc combinatorics_graph_eq_lem_3540 D C c 𝔱 ⟨S⟩ b
  obtain ⟨d, d0, G⟩ := gen sp b
  obtain ⟨E, ce, kl, sumZmodDef_10⟩ := matrix_linear_iff_of_submodule_lem_24 D
  have : Finite {U // IsFinrankEqZeroPred c 𝔱 U} := (matrix_linear_iff_lem_120 D c 𝔱 b).2.1
  choose D₁ h_step_hyp_8978 φ z l using fun U : {U // IsFinrankEqZeroPred c 𝔱 U} => sub D c 𝔱 U b U.2
  choose K f k using fun U => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (D₁ U) (S.C _) _ 3 (matrix_linear_iff_lem_120 _ _ _ (l U).one.1.1).1 three_pos dvd_rfl
  have mk := matrix_linear_eq_lem_5476 fun U => matrix_linear_eq_of_prime_lem_28 (matrix_linear_le_lem_842.1 (K U) (f U)) fun p v _ h σ t => (k U σ (h σ t)).2.1
  have r := fun U => rc _ (S.C _) _ (l U).one.1
  have o : MatrixLinearNs2814 D.L (1 : CoreArithmeticNs1920 D.n ℚ) ∧ ∀ a, CoreArithmeticNs3214 D c a → coeff_deg_sum_mem_lem 1 *ᵥ LT.A.coeff_deg_sum_mem_lem a = LT.A.coeff_deg_sum_mem_lem a := ⟨fun x => by simp, fun a _ => by rw [matrix_mem_lem_142, one_mulVec]⟩
  have a := matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 mk sumZmodDef_10) (matrix_linear_eq_lem_9710 (prime_coprime_val_eq_lem d0) (prime_coprime_val_eq_lem three_pos))
  refine ⟨⟨matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 a (prime_eq_lem_202 (card_prod_zmod_mem_lem D.n d0))) (matrix_linear_eq_lem_5476 fun U => (r U).1))
      fun p v hp ⟨⟨⟨⟨mk, sumZmodDef_10⟩, dp, _⟩, al⟩, h⟩ M AlgClosureLoc2 σ u F m => complex_analytic_eq_lem_432 hp b G dp m ce kl sumZmodDef_10 o.1 o.2 (mul_pos AlgClosureLoc2.1 d0) fun U t => ?_,
    matrix_linear_prop_of_prime_lem_28 (ι := _ ⊕ _) (R := Sum.elim _ fun U p v => ConvexMeasureNs1308 (K U) v.V p) (Sum.forall.2 ⟨fun U => (r U).2, fun U =>
      ⟨K U, f U, 1, one_pos, fun _ _ _ _ _ _ s => s⟩⟩) a fun p v hp h ⟨⟨mk, sumZmodDef_10⟩, dp, core_arithmetic_ne_zero_lem_70⟩ M j matrixDef_390 => ?_⟩,
    matrix_linear_prop_of_prime_lem_28 (fun U => combinatorics_graph_eq_lem_3540 _ (S.C _) _ (l U).one.1) a fun p v hp h ⟨⟨mk, _⟩, dp, _⟩ σ u π F m e => mvpolyPolyDef_182 hp b G dp m ?_ fun U t => ?_⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m (by simpa using ⟨AlgClosureLoc2.1, d0⟩), h _ _ (core_arithmetic_eq_lem_17296 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (matrix_linear_eq_zero_of_inj_lem_4 (l ⟨U, t⟩).mvpoly_poly_le_of_submodule_lem.2.1))) (card_sum_le_lem_134 AlgClosureLoc2 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using matrixDef_390))) d0
    have MatrixLinearNs996 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => complex_analytic_eq_lem_432 hp b G dp m ce kl sumZmodDef_10 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      complex_analytic_eq_lem_432 hp b G dp m ce kl sumZmodDef_10 ty.1.choose_spec.2.1.1 (fun _ => combinatorics_graph_eq_of_matrix_sum_lem hp core_arithmetic_ne_zero_lem_70 b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m MatrixLinearNs996, (h (.inl ⟨U, t⟩) _ j (matrixDef_390.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨h (.inr ⟨U, t⟩), F⟩)
      obtain ⟨δ₁, t₁, e⟩ := tensor_liouville_le_lem_2 (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m MatrixLinearNs996, (h (.inl ⟨U, t⟩) _ j (matrixDef_390.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end PureShimura.MatrixLinearNs832.MatrixLinearNs646
