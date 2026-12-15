import Proofs.CoreArithmetic.HConvexMeasureSites
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Ab.H
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : PolynomialRingsNs280) (l : CoreArithmeticNs1920 D.n ℚ) (r : Fin D.n → AbelianHeightsNs14 g ℚ) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ)
  (Γ : Subgroup (matrixLinearDef_768 D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem core_arithmetic_eq_lem_18194 (matrix_linear_eq_lem_7214 : MatrixLinearNs1964) (matrix_linear_mem_of_tendsto_lem_2 : MatrixLinearNs1732) (matrix_linear_eq_lem_5338 : MatrixLinearNs1684) {D₀ H₀ : PolynomialRingsNs280} {t₀ φ₀ c₀} (s₀ : IsPolynomialRingsNeZeroPred D₀) (i₀ : D₀.MatrixLinearNs62 D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : MatrixStruct80 D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 65) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (q' : ℚ) => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 65) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (p : ℕ) => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 65) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c)))))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 66) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι (fun _ => t₀) (fun _ => t) → MatrixLinearNs974 D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      ConvexMeasureSitesNs2 (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' h_step_hyp_55064 Γ', MatrixStruct80 D l H φ (coreArithmeticDef_224 (α * ι) c₀) ∧ IsMatrixMatrixExistsPred24 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ IsMatrixPrimeNormExistsPred4 H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.MatrixLinearNs62 D l ∧ l * l = 1) ∧
        ConvexMeasureSitesNs2 M N b e (p' * a) (q * q') H 1 r' (fun x => τ (coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀)) h_step_hyp_55064 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → ∃ γ' ∈ Γ', ∀ y, coreArithmeticDef_224 φ (arithmeticAction γ' y) + coreArithmeticDef_224 (α * ι) c₀ = arithmeticAction γ (coreArithmeticDef_224 φ y + coreArithmeticDef_224 (α * ι) c₀)) ∧
        ∀ k c₂, PolynomialRingsNs852 H (fun x => τ (coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀)) M (N * (p' * a)) (N * b) (h_step_hyp_55064 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          PolynomialRingsNs852 D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', matrix_linear_eq_lem_7214⟩ := matrix_linear_eq_lem_7214 D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, matrix_linear_mem_of_tendsto_lem_2⟩ := matrix_linear_mem_of_tendsto_lem_2 n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, matrix_linear_eq_lem_5338⟩ := matrix_linear_eq_lem_5338 q' n g q
  have : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c)))))))) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c₁) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 65) := ⟨PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.le⟩
  have : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c)))))))) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c₃) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 65) := ⟨PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.le⟩
  obtain ⟨e, he⟩ := PureShimuraBounds.CoreArithmeticNs3752.core_arithmetic_eq_lem_6160 (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using matrix_linear_le_lem_226 (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex ia la matrix_linear_eq_lem_6526 o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, h_eq_hyp_7434, kl, absDef_184, sqrtNormIntegralDef, dl, lv, sp⟩ := matrix_linear_eq_lem_7214 D ι X t X α l s deriv_norm_integral_le_lem_2 complexAnalyticDef_134 ex ia la
  obtain ⟨Γ', matrixLinearDef_832, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, matrix_linear_ne_zero_lem_760, h_step_hyp_51224, hj⟩ := matrix_linear_mem_of_tendsto_lem_2 D H l φ _ deriv_norm_integral_le_lem_2 s absDef_184 sqrtNormIntegralDef u kl
  generalize coreArithmeticDef_224 (α * ι) c₀ = z at *
  obtain ⟨ψ, core_arithmetic_iff_lem_206⟩ := artin_galois_le_lem_3720 u
  have fx : ∀ y ∈ H.X, coreArithmeticDef_224 φ y + z ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := fun y m => u.IsAbsExistsPred156.le ⟨y, m, rfl⟩
  obtain ⟨linear_recurrence_eq_lem_96, cm⟩ : SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l₀) ∧ ∀ γ, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → matrixMatrixDef_106 γ * l₀ = l₀ * matrixMatrixDef_106 γ := by
    rcases matrix_linear_eq_lem_6526 with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => val_lt_lem_18.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have ideal_zmod_eventually_lem : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (norm_lt_lem_84 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → ∀ y, coreArithmeticDef_224 φ (arithmeticAction γ' y) + z = arithmeticAction γ (coreArithmeticDef_224 φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← matrix_eq_lem_1854, ← matrix_linear_eq_of_matrix_lem_776, ← a, matrix_linear_eq_of_matrix_lem_776, matrix_eq_lem_1854, arithmeticAction, arithmeticAction, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have norm_abs_exists_lem_4 : ∀ y i, absMeasurableDef H (fun x => τ (coreArithmeticDef_224 φ x + z)) M (N * b) ((fun y => 𝒥 (coreArithmeticDef_224 φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * absMeasurableDef D τ M (N * b) (𝒥 ^ N) (coreArithmeticDef_224 φ y + z) i := fun y i => by simp only [absMeasurableDef, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → ∀ y ∈ H.X, ∀ k,
      j (arithmeticAction γ' y) ^ (a * N * k) * D.detDef_26 (IsAbsPropPred2 D γ) (coreArithmeticDef_224 φ y + z) ^ (N * (p * a) * k) =
        H.detDef_26 (IsAbsPropPred2 H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (coreArithmeticDef_224 φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans deriv_norm_integral_le_lem_2), by omega,
    det_lt_lem_14 h_eq_hyp_7434 (by omega), ⟨absDef_184, sqrtNormIntegralDef⟩, ⟨core_arithmetic_eq_lem_23796 (matrix_linear_eq_lem_5338 D l₀ r τ (X + (3 * X + 2) ^ c₁) deriv_norm_integral_le_lem_2 s (det_lt_lem_14 complexAnalyticDef_134 (by omega)).2.2.2.2.1
      (core_arithmetic_eq_lem_23796 o.IsNormLePred22 (by omega)) l H φ z linear_recurrence_eq_lem_96 absDef_184 sqrtNormIntegralDef (matrix_linear_eq_lem_4126 dl (by omega)) u d1 kl) (by omega),
      ⟨schemes_curves_prop_of_matrix_lem_10 ((hl _).2 ⟨𝒥, o.norm_sum_eq_lem_28.1, fun _ _ => rfl⟩) matrix_linear_ne_zero_lem_760.1 a, o.norm_sum_eq_lem_28.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨matrixLinearDef_832.1, matrixLinearDef_832.2.1, matrixLinearDef_832.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, matrix_linear_le_lem_2040, F, ⟨f1, f2⟩, linear_recurrence_eq_lem_228⟩ => ?_⟩
  · rw [← k.2 _ (linear_recurrence_eq_lem_96 (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine core_arithmetic_eq_lem_17718 (o.fr γ m' (cm γ a2) _ _ (linear_recurrence_eq_lem_96 (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (ideal_zmod_eventually_lem _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (matrixLinearDef_832.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, norm_abs_exists_lem_4, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_abs_exists_lem_4, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.detDef_26 _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (ideal_zmod_eventually_lem y m)
  have finrankDef_12 := fun i => (CoreArithmeticNs3660 H).mul_mem (core_arithmetic_iff_lem_556.1 (f1 i)).1 ((CoreArithmeticNs3660 H).pow_mem h_step_hyp_51224 (a * N * k))
  choose G CoreArithmeticNs3954 G2 using fun i => (hl _).1 (finrankDef_12 i).1
  have ArtinGaloisNs2546 : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (coreArithmeticDef_224 φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, matrix_linear_le_lem_2040.trans (by exact_mod_cast matrix_linear_le_lem_4 (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨CoreArithmeticNs3954 i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := finrankDef_12 i
    obtain ⟨C', h'⟩ := mvpolyPolyIdealDef_66 ψ (-coreArithmeticDef_224 ψ z) C J
    refine ⟨C', J, u.IsAbsExistsPred156 ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (core_arithmetic_iff_lem_206 y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.IsAbsExistsPred156 ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (matrixLinearDef_832.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← ArtinGaloisNs2546 i _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (matrixLinearDef_832.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← ArtinGaloisNs2546 i y v]
    exact (core_arithmetic_iff_lem_556.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := mvpolyPolyIdealDef_66 φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (coreArithmeticDef_224 φ y + z)) (core_arithmetic_iff_lem_556.2 ⟨(CoreArithmeticNs3660 H).mul_mem ((CoreArithmeticNs3660 H).pow_mem matrix_linear_ne_zero_lem_760 _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.IsAbsExistsPred156 ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (val_lt_lem_18.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => ArtinGaloisNs2546 i y m)
  obtain ⟨y, m, rfl⟩ := u.IsAbsExistsPred156.ge ⟨v'.1.1, v⟩
  refine core_arithmetic_eq_lem_17718 (linear_recurrence_eq_lem_228 _ y (core_arithmetic_mem_lem_652 y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast matrix_linear_le_lem_4 (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, norm_abs_exists_lem_4, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (ArtinGaloisNs2546 i y m)
end PureShimura.MatrixLinearNs1676.Ab.H
