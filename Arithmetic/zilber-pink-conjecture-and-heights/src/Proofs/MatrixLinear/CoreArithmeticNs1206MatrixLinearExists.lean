import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.CoreArithmetic.KArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs1206MatrixLinearEq
import Proofs.ArtinGalois.AArtinGaloisExistsPart2
import Proofs.MatrixLinear.LTMatrixLinear828

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.LT.A

theorem matrix_linear_exists_lem_366 (linear_recurrence_eq_lem_798 : PolynomialRingsNs606.artinGaloisDef_426) (cm : MatrixLinearNs806.IsMatrixExistsPred68) : CoreArithmeticNs1968.IsPrimeCoprimeIffPred := fun D p hp y hy t h => by
  obtain ⟨c, hc⟩ := linear_recurrence_eq_lem_798 D
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (t i).natAbs
  obtain ⟨G, q, m, ⟨m0, q0, -⟩, ⟨ideal_zmod_eventually_lem, mvpolyPolyDef_950⟩, a⟩ := (hc y hy t B h).1 fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hB i))
  rw [← Polynomial.coeff_zero_eq_eval_zero] at q0
  obtain ⟨z, N, z0, n1, n0, k⟩ := matrix_linear_eq_lem_10438 hp (mul_ne_zero (Int.natCast_ne_zero.2 m0.ne') q0) q0 ideal_zmod_eventually_lem mvpolyPolyDef_950
  obtain ⟨a1, a2, a3⟩ := a z z0
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k _ rfl
  rw [show (ad D.L ℤ t).map Int.cast = ad D.L ℚ (submoduleDef_248 t) from Matrix.ext fun i j => by
    simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, submoduleDef_248]; simp] at linear_recurrence_eq_lem_844
  refine ⟨_, N, n1, K.complex_analytic_iff_lem_66.2 ⟨n0, linear_recurrence_eq_lem_486, a1.2.2, ⟨MatrixLinearNs2814.core_arithmetic_eq_lem_90 a1.2.2.1 linear_recurrence_eq_lem_486, fun x b => ?_⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, a2, linear_recurrence_eq_lem_844 a3⟩
  obtain ⟨x, b, rfl⟩ := (cm D D _ a1).1.ge b
  show submoduleMatrixMatrixDef_2 _ *ᵥ _ ∈ _
  rwa [mulVec_mulVec, ← matrix_eq_lem_2850, mul_eq_one_comm.1 linear_recurrence_eq_lem_486, matrix_eq_lem_870, one_mulVec]

theorem primeCardDef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (c : Lie.CombinatoricsGraphAlgNs A) (s : Aᵀ = A) (h : 2 ≤ r) {μ : Fin r → ℤ} (z : μ ≠ 0) :
    ∃ μ', Lie.IsMatrixLinearExistsPred280 A μ μ' ∧ μ' ≠ μ ∧ μ' ≠ -μ := by
  by_contra! k
  have w : ∀ i, μ i ≠ 0 → A *ᵥ Pi.single i (μ i) = μ + μ := fun i a => by
    have := k _ ⟨_, .s 0 i .z, rfl⟩ fun e => a (by simpa [c.two] using congrFun e i)
    rw [zero_vecMul, sub_zero, zero_add, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add] at this
    exact this
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨d, -, p⟩ := c.pos
  have := Fin.nontrivial_iff_two_le.2 h
  refine Set.singleton_ne_univ i (c.con {i} ⟨i, rfl⟩ ?_)
  rintro _ rfl j b
  have e : μ j ≠ 0 := fun e => b (by simpa [e, show μ _ ≠ 0 from a, show A j _ = A _ j from (congrFun₂ s j _).symm] using congrFun (w _ a) j)
  by_contra n
  have := eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul (det_mul A _ ▸ p.det_pos.ne')) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 ((w j e).trans (w _ a).symm)))
  exact e (by simpa [Pi.single_eq_of_ne (show j ≠ _ from n)] using congrFun this j)

theorem artin_galois_eq_lem_2130 (mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs3740.IsMatrixLinearExistsPred224) : CoreArithmeticNs1968.IsMatrixDetCardExistsPred := by
  rintro D ⟨E, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, al⟩ ⟨n0, sum_eq_lem_636⟩
  have : Nonempty (Fin D.n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (sum_eq_lem_636 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := matrix_linear_mem_of_submodule_lem_112.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (matrix_linear_eq_lem_12662 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [matrix_linear_iff_lem_1120.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (matrix_eq_lem_1910 x y))).resolve_left u
  replace al := al j
  obtain ⟨F, IsMatrixSumEqPred2, r2, σ, z⟩ := ty j
  dsimp only at al
  generalize P j = P at al F z
  generalize U j = U at hU P al F z
  subst hU
  have t := det_eq_lem_342 P
  refine mvpoly_poly_le_of_submodule_lem D ⟨fun e => z (funext fun i => artin_galois_prop_lem_1150 ((matrix_linear_eq_lem_5466 P σ i).symm.trans ?_) (artin_galois_exists_lem_728 (t.e0 i))), sum_eq_lem_636⟩ (by_contra fun b => ?_)
    ⟨_, mem_connectedComponentIn D.mem, E, _, _, P, cm, F, IsMatrixSumEqPred2, r2⟩
  · rw [show mvpoly_poly_eq_lem_10 D.y₀ = 0 from funext fun k => by simp [mvpoly_poly_eq_lem_10, e]]; simp
  obtain ⟨μ', w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := primeCardDef P.matrix_linear_le_lem_378.1 IsMatrixSumEqPred2 r2 z
  obtain ⟨ρ, rfl⟩ := al σ _ w
  have polynomial_rings_exists_of_coeff_lem_6 : ¬ CoreArithmeticNs226 E σ ρ := fun h => (h.IsCoreArithmeticEqPred2 cm).elim (fun h => abelianHeightsDef_260 (polynomial_rings_eq_lem_2986 P h)) fun h => complexAnalyticDef_38 (artin_galois_eq_lem_8808 P h)
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := matrix_linear_iff_of_submodule_lem_24 D.mem P t cm
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, (LinearMap.toMatrix' π).map φ = q • 1 := fun φ => by_contra fun h => b ⟨_, fun z => by
    have : LinearMap.toMatrix' π * ad D.L ℂ (matrixLinearDef_828 _ z) = ad D.L ℂ (matrixLinearDef_828 _ z) * LinearMap.toMatrix' π := ext_iff_mulVec.2 fun v => by
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact (matrix_linear_le_lem_512 _ v).trans (core_arithmetic_ne_zero_lem_70 _ v)
    ext i j
    simpa [matrix_linear_eq_lem_13454, mul_apply, mul_comm (π _ _), ← Rat.smul_def, mul_comm (φ _)] using congrArg φ (congrFun₂ this i j), not_exists.1 h⟩
  obtain ⟨o⟩ := this
  have e : LinearMap.toMatrix' π = LinearMap.toMatrix' π o o • 1 := Matrix.ext fun a a' => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      obtain ⟨q, h⟩ := k φ
      have h : ∀ a a', φ (LinearMap.toMatrix' π a a') = (q • (1 : CoreArithmeticNs1920 D.n ℚ)) a a' := congrFun₂ h
      generalize LinearMap.toMatrix' π = M at h
      by_cases e : a = a' <;> simp [e, h])
  generalize LinearMap.toMatrix' π o o = s at e
  have e' : ∀ x, π x = s • x := fun x => by rw [← LinearMap.toMatrix'_mulVec, e, smul_mulVec, one_mulVec]
  let i : Fin (r j) := ⟨0, P.matrix_linear_le_lem_378.2⟩
  obtain rfl : s = 1 := smul_left_injective ℂ (t.e0 i) ((e' _).symm.trans ((p2 _ (submodule_mem_lem_332 i)).trans (one_smul _ _).symm))
  have a : ∀ x, x ∈ CoreArithmeticNs2152 D.L P.e P.f := fun x => by simpa [e'] using p1 x
  exact t.tensorLiouvilleDef_12 i (by simpa only [artin_galois_eq_lem_2548] using t.polynomialRingsDef_124 F polynomial_rings_exists_of_coeff_lem_6 (a (S σ.symm (P.e i))) (a (S ρ.symm (P.f i))))

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
