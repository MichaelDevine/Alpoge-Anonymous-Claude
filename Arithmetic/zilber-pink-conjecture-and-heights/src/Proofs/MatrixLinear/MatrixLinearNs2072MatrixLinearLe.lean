import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.MatrixLinearNs2644Den
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs2072CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint)
variable {D₀ D : PolynomialRingsNs280} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : CoreArithmeticNs1920 D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
section
variable (a : MatrixLinearNs16 D e) (S : Sc D₀ D (e * submoduleMatrixMatrixDef_2 ι) e s)
include S
include a
end
theorem matrix_linear_le_lem_1554 (num : MatrixLinearNs1174) (cen : MatrixLinearNs1590) (s₀ : IsPolynomialRingsNeZeroPred D₀) {y : IsPolynomialRingsEqPred490 D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisEqPred2082 y).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ D ι X, IsPolynomialRingsNeZeroPred D →
    D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → MatrixLinearReductionNs D ((X + 2) ^ c) (coreArithmeticDef_224 ι y) := by
  obtain ⟨c, cen⟩ := cen n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K, k⟩ := PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2644.core_arithmetic_le_lem_1044 D₀ y
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := cen D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, witt_subspace_eq_lem_336, hq⟩ := matrix_linear_exists_lem_808 b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, submoduleDef_248 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ PolynomialRingsNs1684.matrixMatrixDef_106 ω *ᵥ ι *ᵥ submoduleDef_248 (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (submoduleDef_248 a ᵥ* matrix_linear_mem_lem_2370 D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (submoduleDef_248 a ᵥ* matrix_linear_mem_lem_2370 D.L ℚ))) fun ω w x => by
      change (submoduleDef_248 a ᵥ* matrix_linear_mem_lem_2370 D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = submoduleDef_248 (Pi.single i 1) from funext fun j => by simp [submoduleDef_248, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← core_arithmetic_eq_lem_15176]
    simpa [submoduleDef_248, PolynomialRingsNs1684.matrixMatrixDef_106, matrix_linear_eq_lem_6312, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have linear_recurrence_eq_lem_486 := ((num D l _ m _ m).2.2.2.2.2.2.2 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) (ω.map Int.cast *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v))).2
  rw [show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ ω.map Int.cast *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v) = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_mem_lem_2370, mulVec, dotProduct]] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 : euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y) (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := matrix_linear_eq_lem_10268 s₀ s₁ b y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (polynomial_rings_exists_of_coeff_lem_6 s₀)
    have p0 := matrix_linear_le_lem_2120 m (submoduleMatrixMatrixDef_2 ι *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1)))
    have t2 : euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y) (submoduleMatrixMatrixDef_2 ι *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) (k i) (matrix_linear_le_lem_2120 hy _) n.cast_nonneg))
    rw [core_arithmetic_eq_lem_15176, matrix_linear_exists_of_matrix_lem_18, ← matrix_eq_lem_1592, euclid_norm_eq_lem_8, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast matrix_linear_exists_lem_1464 _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (linear_recurrence_eq_lem_486.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (by positivity)).trans_eq ?_)) (matrix_linear_le_lem_2120 m _)
  push_cast; ring
theorem matrix_linear_eq_lem_2474 (num : MatrixLinearNs1174) (cen : MatrixLinearNs1590) : MatrixLinearNs2184 := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.matrix_linear_eq_lem_14106.1
  obtain ⟨c₁, h1⟩ := matrix_linear_le_lem_1554 num cen s₀ C.matrix_linear_eq_lem_14106.2.2.2 n
  choose c h_eq_hyp_5898 hc using fun i => (core_arithmetic_exists_lem_212 s₀ (C.inv i).2.2.1).ex
  obtain ⟨c₂, l₂⟩ : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs332 D₀ y₀ t₀) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c₂ : ℕ => ∀ i, c i ≤ c₂ := .intro (Finset.univ.sup c)
    (b := ⟨fun R s => Finset.sup_le fun i _ => (h_eq_hyp_5898 i).le R ⟨s.1.1, s.2.2 i⟩⟩) fun i => Finset.le_sup (Finset.mem_univ i)
  clear h_eq_hyp_5898
  refine ⟨c₁ + c₂ + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := convexMeasureDef_26 s₀ s₁ b
  have h := submodule_abs_mem_lem_16 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have convexMeasureDef_126 : ∀ i, submoduleMatrixMatrixDef_2 (t i) * submoduleMatrixMatrixDef_2 ι = submoduleMatrixMatrixDef_2 ι * submoduleMatrixMatrixDef_2 (t₀ i) := fun i => by rw [← matrix_eq_lem_2850, (E i).1, matrix_eq_lem_2850]
  have st : ∀ i j, s j * submoduleMatrixMatrixDef_2 (t i) = submoduleMatrixMatrixDef_2 (t₀ i) * s j := fun i j =>
    matrix_linear_eq_lem_1024 (p j) (S j) (convexMeasureDef_126 i) (fun _ => matrix_linear_eq_lem_3062 (E i).2) fun _ => matrix_linear_eq_lem_3062 (C.inv i).2.2.1
  have fx : ∀ i v, coreArithmeticDef_224 (t₀ i) v = v → coreArithmeticDef_224 (t i) (coreArithmeticDef_224 ι v) = coreArithmeticDef_224 ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (convexMeasureDef_126 i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, matrix_linear_le_lem_1340 (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨h_step_hyp_41136, w₀, q⟩ := C.matrix_linear_eq_lem_14106.2.1
    obtain ⟨ω, w, z⟩ := matrix_linear_exists_lem_1260 s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).mvpolyPolyIdealDef_138, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (matrix_eq_lem_1740 (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : CoreArithmeticNs1920 D.n ℚ}, (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * A = A * ω) → (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * B = B * ω) → ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := matrix_linear_eq_of_mvpoly_poly_lem_8 b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : MatrixLinearNs2814 D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ matrixDef_478 D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ matrixDef_478 D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (combinatoricsGraphDef_12 w).ad, (combinatoricsGraphDef_12 w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (matrix_linear_eq_of_mvpoly_poly_lem_8 b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.matrix_linear_eq_lem_14106.2.2.2
  have linear_recurrence_eq_lem_96 := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (submoduleMatrixMatrixDef_2 (t i)) (submoduleMatrixMatrixDef_2 (t i)) := ⟨by rw [← matrix_eq_lem_2850, t2, matrix_eq_lem_870], fun x => by
      induction (matrix_linear_mem_lem_2534 : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, hm, matrix_eq_lem_2850]
      | zero => simp [sum_eq_zero_lem_176]
      | add x z _ _ a b => rw [mulVec_add, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.MatrixLinearNs62 D (t i) := ⟨tensor_liouville_prop_lem_2.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.matrix_linear_prop_of_mvpoly_poly_lem_2 (a := coreArithmeticDef_224 ι y₀) ((congrArg (· ∈ D.X) linear_recurrence_eq_lem_96).mpr m) (matrix_linear_mem_lem_2604 m) ((matrix_linear_iff_lem_1008 m).ge o)⟩
  refine ⟨io, t2, linear_recurrence_eq_lem_96, ?_, ?_⟩
  · obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := sum_exists_lem_242 D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (matrix_linear_mem_of_submodule_lem_124 p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, core_arithmetic_ne_zero_lem_70])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (polynomial_rings_exists_of_coeff_lem_6 s₁).ne'))).1
    have tendsto_norm_eventually_lem := mvpolyPolyIdealDef_138 (S j')
    refine ⟨e j', submodule_mem_lem_362 (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := matrix_linear_le_lem_512 (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← tendsto_norm_eventually_lem, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [matrix_linear_eq_lem_12614, ← abelianHeightsDef_260, ← (S j').mvpolyPolyIdealDef_138, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at complexAnalyticDef_38
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, tendsto_norm_eventually_lem] at A
        exact (matrix_linear_eq_lem_12614 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using complexAnalyticDef_38))
      · rintro _ ⟨v, rfl⟩ integralDef_28
        refine ⟨_, complexAnalyticDef_128 (coreArithmeticDef_224 ι _) ⟨submoduleMatrixMatrixDef_2 ι *ᵥ v, ?_⟩ (fx i _ integralDef_28), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (matrix_eq_lem_1740 (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').mvpolyPolyIdealDef_138, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, artinGaloisDef_752 a1, mul_one]
  obtain ⟨t', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := hc i D ι X X b
  obtain rfl := matrix_linear_eq_of_mvpoly_poly_lem_8 b core_arithmetic_exists_lem_182 (E i).2 (witt_subspace_eq_lem_336.trans (E i).1.symm)
  refine ⟨det_eq_lem_328 (det_eq_lem_328 a1 io) (det_eq_lem_346 a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, artinGaloisDef_752 a1],
    matrix_linear_eq_lem_4126 (combinatorics_graph_eq_lem_24 (combinatorics_graph_eq_lem_24 a2 matrix_linear_ne_zero_lem_334) (matrix_linear_eq_of_det_abs_lem a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + c₂ := (l₂ i).trans le_add_self
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
