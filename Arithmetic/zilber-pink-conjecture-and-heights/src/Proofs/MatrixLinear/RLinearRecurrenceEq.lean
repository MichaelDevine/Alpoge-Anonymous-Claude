import Proofs.MatrixLinear.RMatrixEq2382
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up matrix_eq_lem_1104)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}

theorem linear_recurrence_eq_lem_954 (δ δ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) {σ : ArtinGaloisNs1088 g} (h : σ ∈ absDef_314 g) : MatrixLinearNs2372.arithmeticAction (δ * δ').1 σ = MatrixLinearNs2372.arithmeticAction δ.1 (MatrixLinearNs2372.arithmeticAction δ'.1 σ) := by
  obtain ⟨l1, sqrtNormIntegralDef, -, core_arithmetic_le_lem_2090⟩ := abelian_heights_eq_lem_1568 g
  rw [l1, l1, l1, ← ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef δ').1).2 σ h).2.2 _ (sqrtNormIntegralDef δ).1, ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, Submonoid.coe_mul]
theorem linear_recurrence_eq_lem_854 (σ : ArtinGaloisNs1088 g) : MatrixLinearNs2372.arithmeticAction (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g).1 σ = σ := by
  rw [(abelian_heights_eq_lem_1568 g).1, Submonoid.coe_one, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_1702, ((abelian_heights_eq_lem_1568 g).2.2.1 σ).1]
theorem artin_galois_eq_lem_6384 (γ γ' : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (γ * γ') y = arithmeticAction γ (arithmeticAction γ' y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_940 γ γ')).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_mem_lem_12 (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction 1 y = y := (congrArg (· *ᵥ y) matrix_eq_lem_1670).trans (one_mulVec y)
theorem polynomial_rings_eq_lem_90 (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D 3).1 γ).1 a).1
theorem matrix_linear_eq_lem_13530 (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D (arithmeticAction γ y) (arithmeticAction γ v) = euclid_norm_eq_lem_8 D y v :=
  A.Is.euclid_norm_eq_lem_8 (m := D.mem) (m' := D.mem) ⟨(matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 a)⟩ y v
theorem matrix_linear_mem_lem_160 (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (c : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := by
  refine ⟨(polynomial_rings_eq_lem_90 a).2.le ⟨y, hy.1, rfl⟩, ?_⟩
  have := congrArg submoduleMatrixMatrixDef_2 c
  rw [matrix_eq_lem_2850, matrix_eq_lem_2850, show submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) = artinGaloisDef_1108 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
  rw [arithmeticAction, mulVec_mulVec, show artin_galois_iff_lem_86 l * _ = _ from this.symm, ← mulVec_mulVec, show submoduleMatrixMatrixDef_2 l *ᵥ y = y from hy.2]
theorem matrix_linear_eq_lem_6378 (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {Z : ℕ} (h : MatrixLinearReductionNs D Z y) : MatrixLinearReductionNs D Z (arithmeticAction γ y) := ⟨(polynomial_rings_eq_lem_90 a).2.le ⟨y, h.1, rfl⟩, fun u u0 => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have := h.2 (γ⁻¹.1 *ᵥ u) fun z => u0 (by rw [← e, z, mulVec_zero])
  change 1 ≤ Z * euclid_norm_eq_lem_8 D _ (card_iff_lem_18 _) at this ⊢
  rwa [← matrix_linear_eq_lem_13530 a, arithmeticAction, arithmeticAction, ← submodule_abs_exists_lem_46, e] at this⟩
def CoreArithmeticInjNs2 (h : ConvexMeasureNs1758 D l r τ B q) (N : ℕ) : Subgroup (matrixLinearDef_768 D.n × MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) where
  carrier := {a | a.1 ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs2372.TensorLiouvilleNs68 N a.2.1 1 ∧ matrixMatrixDef_106 a.1 * l = l * matrixMatrixDef_106 a.1 ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ (arithmeticAction a.1 y) = MatrixLinearNs2372.arithmeticAction a.2.1 (τ y)}
  one_mem' := ⟨one_mem _, matrix_eq_lem_1104.2 rfl, show artinGaloisDef_1108 ℚ 1 * l = l * artinGaloisDef_1108 ℚ 1 by rw [matrix_eq_lem_1670, one_mul, mul_one],
    fun y _ => (congrArg τ (matrix_linear_mem_lem_12 y)).trans (linear_recurrence_eq_lem_854 _).symm⟩
  mul_mem' := fun {a b} ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ => ⟨mul_mem a1 mvpoly_poly_eq_lem_1986, matrix_eq_lem_1104.2 ((map_mul _ a.2.1 b.2.1).trans (by
    rw [matrix_eq_lem_1104.1 a2, matrix_eq_lem_1104.1 polynomial_rings_eq_lem_4406, ← map_mul, one_mul])), show artinGaloisDef_1108 ℚ (a.1 * b.1) * l = l * artinGaloisDef_1108 ℚ (a.1 * b.1) from
      (matrix_eq_lem_940 (R := ℚ) a.1 b.1).symm ▸ Commute.mul_left a3 polynomial_rings_eq_lem_3516, fun y hy => by
        rw [Prod.fst_mul, Prod.snd_mul, artin_galois_eq_lem_6384, polynomial_rings_le_lem_1128 _ (matrix_linear_mem_lem_160 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 hy), polynomial_rings_exists_lem_690 y hy, linear_recurrence_eq_lem_954 _ _ (sumDef_8 h hy)]⟩
  inv_mem' := fun {a} ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ => by
    have c : matrixMatrixDef_106 a.1⁻¹ * l = l * matrixMatrixDef_106 a.1⁻¹ := by
      obtain ⟨e1, e2⟩ : matrixMatrixDef_106 a.1 * matrixMatrixDef_106 a.1⁻¹ = 1 ∧ matrixMatrixDef_106 a.1⁻¹ * matrixMatrixDef_106 a.1 = 1 := matrix_linear_eq_lem_8980 a.1
      linear_combination (norm := noncomm_ring) e2 * l * matrixMatrixDef_106 a.1⁻¹ - matrixMatrixDef_106 a.1⁻¹ * a3 * matrixMatrixDef_106 a.1⁻¹ - matrixMatrixDef_106 a.1⁻¹ * l * e1
    refine ⟨inv_mem a1, matrix_eq_lem_1104.2 ?_, c, fun y hy => ?_⟩
    · rw [← MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 a.2, map_mul, matrix_eq_lem_1104.1 a2, map_one, mul_one, Prod.snd_inv]
    · have f := matrix_linear_mem_lem_160 (inv_mem a1) c hy
      have := polynomial_rings_le_lem_1128 _ f
      rw [← artin_galois_eq_lem_6384, mul_inv_cancel, matrix_linear_mem_lem_12] at this
      rw [Prod.fst_inv, Prod.snd_inv, this, ← linear_recurrence_eq_lem_954 _ _ (sumDef_8 h f), inv_mul_cancel, linear_recurrence_eq_lem_854]

theorem IsArtinGaloisLtPred2 {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) : 0 < H.relIndex K ∧ H.relIndex K ≤ (2 * P + 1) ^ Fintype.card ι := by
  obtain ⟨S, s1, s2⟩ := MatrixLinearNs2372.MatrixLinearNs1854.T.count_2 P (fun e (p : K ⧸ H.subgroupOf K) => ∃ a : K, a = p ∧ e = d a⁻¹) (by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    have := k a⁻¹ b⁻¹ e
    rw [Subgroup.coe_inv _ b, inv_inv] at this
    exact QuotientGroup.eq.2 this)
  let _ : Fintype (K ⧸ H.subgroupOf K) := ⟨S, fun p => s2 _ p (b _) ⟨_, p.out_eq, rfl⟩⟩
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le s1⟩
theorem abelian_heights_le_lem_14 (B N c c₁ : ℕ) {k m : ℕ} (l : k ≤ m) : (2 * (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N) + 1) ^ k ≤
    (B + N + 2) ^ (((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * m) := by
  rw [pow_mul (B + N + 2)]
  refine (Nat.pow_le_pow_left (Nat.cast_le (α := ℝ).1 ?_) _).trans (Nat.pow_le_pow_right (by positivity) l)
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have WittSubspaceWeightNs10 : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + N + 2 := ⟨_, rfl⟩
  have core_arithmetic_le_lem_5742 : 2 ≤ x := by linarith
  have x1 : ∀ k, x ≤ x ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.add_one_ne_zero
  have core_arithmetic_le_lem_1694 : ((B : ℝ) + B + 2) ^ c₁ ≤ x ^ (2 * c₁ + 1) := (pow_le_pow_left₀ (by positivity) (by nlinarith) c₁).trans
    ((pow_mul x 2 c₁).ge.trans (computable_le_lem_16 core_arithmetic_le_lem_5742 (Nat.le_succ _)))
  have y2 : (((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 ≤ x ^ ((2 * c₁ + 1 + 1) * c * 3 + 1) := by
    refine le_trans ?_ (computable_le_lem_16 core_arithmetic_le_lem_5742 (Nat.le_succ _))
    rw [pow_mul, pow_mul]
    gcongr
    linarith [core_arithmetic_eq_lem_192 core_arithmetic_le_lem_5742 (2 * c₁ + 1), x1 (2 * c₁)]
  rw [← hx]
  generalize (2 * c₁ + 1 + 1) * c * 3 = k at y2
  linarith [core_arithmetic_eq_lem_192 core_arithmetic_le_lem_5742 (k + 1), core_arithmetic_eq_lem_192 core_arithmetic_le_lem_5742 (k + 1 + 1), core_arithmetic_eq_lem_192 core_arithmetic_le_lem_5742 (k + 1 + 1 + 1), x1 k]
theorem matrix_linear_eq_lem_346 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_10620 : IsConvexMeasureExistsPred44) (mvpolyPolyDef_720 : IsMatrixLinearExistsPred208) : IsMatrixLinearExistsPred414 := fun n g q => by
  obtain ⟨c, idealDef_134⟩ := idealDef_134 matrix_linear_exists_lem_470 core_arithmetic_eq_lem_10620 n g q
  obtain ⟨c₁, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h l1 N MatrixLinearNs996 => ?_⟩
  have fx : ∀ v, artin_galois_iff_lem_86 l *ᵥ v = v := fun v => by rw [l1, show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec]
  have cm : ∀ γ, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, IsConvexMeasureExistsPred82, -⟩ := mvpolyPolyDef_720 D B n1 s1 linear_recurrence_eq_lem_486 B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fx _⟩
  obtain ⟨m, V, R, z, idealDef_134⟩ := idealDef_134 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h
  obtain ⟨⟨t, -, t2, -, matrix_linear_lt_lem_352⟩, idealDef_134⟩ := idealDef_134 ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := idealDef_134 y hy IsConvexMeasureExistsPred82
  choose _ δ hδ using fun a : D.core_arithmetic_eq_of_matrix_lem_476 3 => idealDef_134 _ (matrix_linear_mem_lem_160 a.2 (cm _) hy) (matrix_linear_eq_lem_6378 a.2 IsConvexMeasureExistsPred82)
  obtain ⟨ζ, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := h.cen
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixMatrixDef_80 '' Z)
  choose W abelianHeightsDef_260 complexAnalyticDef_38 using f1
  have hs := (Submodule.span ℝ (matrixMatrixDef_80 '' Z)).finrank_le
  have zc : ∀ k, ζ * matrixMatrixDef_80 (W k) = matrixMatrixDef_80 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 ((matrix_linear_ne_zero_lem_38 A' a').2.2.1 _ (abelianHeightsDef_260 k))).trans (matrix_eq_lem_2440 _ _))) ζ matrix_linear_mem_lem_1776).eq
  rw [← f2, ← funext complexAnalyticDef_38] at matrix_linear_mem_lem_1776
  clear complexAnalyticDef_38 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (matrixMatrixDef_80 '' Z)) = s at hs W abelianHeightsDef_260 matrix_linear_mem_lem_1776 zc
  let d : D.core_arithmetic_eq_of_matrix_lem_476 3 → Option (Fin D.n ⊕ Fin s) → AbelianHeightsNs14 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => separable_eq_lem_16 R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (matrixLinearDef_768 D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ CoreArithmeticInjNs2 h N := ⟨(CoreArithmeticInjNs2 h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.core_arithmetic_eq_of_matrix_lem_476 3 → AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := fun a => LinearMap.mulRight ℝ (matrixMatrixDef_80 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixMatrixDef_80 (u.elim (fun i => separable_eq_lem_16 R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (matrixMatrixDef_80 (u.elim (fun i => separable_eq_lem_16 R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg matrixMatrixDef_80 (congrFun e (some u))
      simp only [d, Option.elim, matrix_eq_lem_2440] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) matrix_linear_mem_lem_1776
    have matrix_linear_eq_lem_9940 : ∀ x, φ a (contDef_18 r (arithmeticAction a x)) = φ b (contDef_18 r (arithmeticAction b x)) := fun x => by
      obtain ⟨c, rfl⟩ := sum_eq_lem_1468 P x
      simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← submodule_abs_exists_lem_46]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), matrix_eq_lem_1104.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 (δ a), Submonoid.coe_mul, map_mul, map_mul, matrix_eq_lem_1104.1 (show MatrixLinearNs2372.TensorLiouvilleNs68 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := matrix_linear_mem_lem_160 a.2 (cm _) (matrix_linear_mem_lem_160 (inv_mem b.2) (cm _) hx)
    have := matrix_linear_eq_lem_9940 (arithmeticAction b.1⁻¹ x)
    rw [← artin_galois_eq_lem_6384 b.1, mul_inv_cancel, matrix_linear_mem_lem_12] at this
    rw [linear_recurrence_eq_lem_954 _ _ (sumDef_8 h hx), ← (matrix_linear_eq_lem_7998 g).2.1 (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 (δ a) (sumDef_8 h f)).1 (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 (δ b) (sumDef_8 h hx)).1 (by
      rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 _ (sumDef_8 h f), MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 _ (sumDef_8 h hx), (matrix_linear_mem_lem_616 _ f).2, (matrix_linear_mem_lem_616 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, complex_analytic_eq_lem_734, complex_analytic_eq_lem_734, this]), ← linear_recurrence_eq_lem_954 _ _ (sumDef_8 h f), inv_mul_cancel, linear_recurrence_eq_lem_854, artin_galois_eq_lem_6384]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := IsArtinGaloisLtPred2 (ι := Option (Fin D.n ⊕ Fin s) × artinGaloisDef_1040 g × artinGaloisDef_1040 g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := matrix_linear_mem_lem_160 a.2 (cm _) hy
    push_cast at t t2 matrix_linear_lt_lem_352 hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 matrix_linear_lt_lem_352 hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, PolynomialRingsNs660 (matrixMatrixDef_80 A) → val_iff_lem_8 (artinGaloisDef_132 (τ (arithmeticAction a y))) (matrixMatrixDef_80 A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (abs_le_lem_1710 t (by
        have := (hδ a).hA _ s i j
        rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := z.val_iff_lem_8 h f (fx (card_iff_lem_18 (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show euclid_norm_eq_lem_8 D (arithmeticAction a y) (card_iff_lem_18 (a.1.1 *ᵥ P.1ᵀ i)) = euclid_norm_eq_lem_8 D y (card_iff_lem_18 (P.1ᵀ i)) by rw [submodule_abs_exists_lem_46]; exact matrix_linear_eq_lem_13530 a.2 y _] at polynomial_rings_eq_lem_4406
      exact k _ mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406.trans ((matrix_linear_le_lem_98 t (matrix_linear_lt_lem_352.trans_eq (pow_one T).symm) (matrix_linear_le_lem_98 t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (core_arithmetic_le_lem_3396 hy.1 _)) (mul_nonneg (sq_nonneg _) (core_arithmetic_le_lem_3396 hy.1 _))).trans (computable_le_lem_16 t (by omega))))
    · have mvpoly_poly_eq_lem_1986 := matrix_iff_lem_168.2 (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).2.1
      refine k _ mvpoly_poly_eq_lem_1986 ((matrix_linear_eq_lem_6066 (sumDef_8 h f) mvpoly_poly_eq_lem_1986 ?_).trans_le (le_trans (by exact_mod_cast (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(matrix_linear_mem_lem_616 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (matrix_linear_ne_zero_lem_38 _ (abelianHeightsDef_260 i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace core_arithmetic_le_lem_2850 := core_arithmetic_le_lem_2850.trans (abelian_heights_le_lem_14 B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at core_arithmetic_le_lem_2850 ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩

end PureShimura.CoreArithmeticNs3740.R
