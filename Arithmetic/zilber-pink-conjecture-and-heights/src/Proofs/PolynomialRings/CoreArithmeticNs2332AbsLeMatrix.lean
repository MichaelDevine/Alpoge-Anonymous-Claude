import Proofs.MatrixLinear.YMatrixLinearExistsPart2
import Proofs.CoreArithmetic.MatrixLinearNs1676CoreArithmeticExists
import Proofs.CoreArithmetic.MatrixLinearNs1676DetAbsExists
import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff
import Proofs.MatrixLinear.MatrixLinearNs1982PolynomialRings952
import Proofs.WittSubspace.KAbs16

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 CoreArithmeticNs40 Int)
open CombinatoricsGraphNs1064 (IsDiffAbsExistsPred IsAbsPropPred2 AbelianHeightsNs112)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open Z.PolynomialRingsNs1000 (det_eq_lem_310 det_eq_lem_268 combinatorics_graph_eq_lem_684)

theorem abs_le_of_matrix_lem_4 {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.ArtinGaloisNs3004.matrix_linear_exists_of_poly_lem (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem polynomial_rings_eq_lem_5634 (a : D.MatrixLinearNs1498) (t : ℂ) (z : Fin a.m → ℂ) : a.sumDef_266 (t • z) = t • a.sumDef_266 z := by
  simp only [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem polynomial_rings_eq_lem_616 (a : D.MatrixLinearNs1498) (z : Fin a.m → ℂ) : CoreArithmeticNs1746 (fun t => D.e2 (a.sumDef_266 ((t : ℂ) • z))) (ad D.L ℂ (a.sumDef_266 z)) :=
  ⟨by simp [polynomial_rings_eq_lem_5634, CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_1408, -zero_smul, zero_smul ℂ (a.sumDef_266 z)], fun s t => by simp only [ofReal_add, add_smul, matrix_eq_lem_2954], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.sumDef_266 z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.sumDef_266 z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [polynomial_rings_eq_lem_5634, PolynomialRingsNs280.e2, matrix_linear_eq_zero_lem_1314, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev matrixDef_496 (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : MatrixLinearNs1520 D.n := (⊤ : MatrixLinearNs1520 H.n).map φ.mulVecLin
variable (s' : IsPolynomialRingsNeZeroPred H) (s : IsPolynomialRingsNeZeroPred D) (b : IsMatrixPrimeNormExistsPred4 H D φ N X)
include s' s b
theorem closed_eq_lem_28 : D.ArtinGaloisNs1668 (matrixDef_496 φ) (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀) ∧ D.submoduleAbsDef (matrixDef_496 φ) (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀) = (submoduleMatrixMatrixDef_2 φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := matrix_linear_eq_zero_lem_1542 s' s b
  refine ⟨abelian_heights_eq_lem_404 ⟨b.2.2.2.1 _ mvpoly_poly_coeff_le_lem_62, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (matrix_linear_eq_zero_lem_964 (b.2.2.1 u).symm v).symm⟩,
    submodule_mem_lem_98 φ ▸ ⟨_, matrix_linear_mem_lem_2534, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (submodule_mem_lem_98 φ).le k
    obtain rfl : submoduleMatrixMatrixDef_2 φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.abs_le_of_sum_lem (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, submodule_mem_lem_98 φ ▸ ⟨y - H.y₀, matrix_linear_mem_lem_2534, map_sub _ _ _⟩⟩
theorem matrix_sum_eq_zero_lem {Z : IsPolynomialRingsEqPred490 H.n ℂ} {x y : IsPolynomialRingsEqPred490 H.n ℝ} (m : y ∈ H.X) : D.SchemesCurvesNs116 ((submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ Z) (submoduleMatrixMatrixDef_2 φ *ᵥ x) (submoduleMatrixMatrixDef_2 φ *ᵥ y) ↔ H.SchemesCurvesNs116 Z x y := by
  have h := (matrix_linear_eq_zero_lem_1542 s' s b).1
  simpa only [add_zero, IsTensorLiouvilleMemPred2, PolynomialRingsNs280.SchemesCurvesNs116] using h.mvpoly_poly_eq_lem_4 (x := x) (h.e2 Z) (by rw [matrix_linear_eq_lem_11858, map_zero, mulVec_zero]) m
theorem pull (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (a : D.MatrixLinearNs1498) (n : ∀ j, submoduleDef_248 (a.N j) ∈ matrixDef_496 φ) : ∃ (a' : H.MatrixLinearNs1498) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ a'.sumDef_266 (ζ z) = a.sumDef_266 z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ core_arithmetic_eq_lem_15176 using n
  obtain ⟨d, d0, hd⟩ := polynomial_rings_prop_of_submodule_sum_lem (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := artin_galois_le_lem_3720 b.2.1
  have e : ∀ j, φ *ᵥ submoduleDef_248 (n j) = submoduleDef_248 ((d : ℤ) • a.N j) := fun j => by
    rw [show submoduleDef_248 (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from core_arithmetic_eq_lem_15176 j]
    exact funext fun i => by simp [submoduleDef_248]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← matrix_linear_eq_zero_lem_1314, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : CoreArithmeticNs1920 k ℤ) x, submoduleDef_248 (A *ᵥ x) = f k A *ᵥ submoduleDef_248 x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have matrix_linear_mem_lem_1776 : ∀ z : Fin a.m → ℂ, (submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.sumDef_266 ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (n j))) from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248], ← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_1592, e]
    exact funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(matrix_linear_mem_lem_1776 _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := matrix_linear_mem_lem_1776 fun j => g j
    rw [show ∑ j, _ = (0 : IsPolynomialRingsEqPred490 H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      polynomial_rings_eq_lem_5634, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266] using congrFun this i)) j
  · have := matrix_linear_eq_zero_lem_964 (w i) (submoduleDef_248 (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.polynomialRingsDef_124 i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show submoduleDef_248 (0 : IsPolynomialRingsEqPred490 D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_226 (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.polynomialRingsDef_124 i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (closed_eq_lem_28 s' s b).1 fun j => ⟨v j, trivial, core_arithmetic_eq_lem_15176 j⟩
    obtain ⟨y, m', rfl⟩ := (closed_eq_lem_28 s' s b).2.le (k _ _ y ((closed_eq_lem_28 s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (matrix_sum_eq_zero_lem s' s b m').1 (by rw [matrix_linear_mem_lem_1776]; exact t)⟩
theorem matrix_linear_prop_of_matrix_lem (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) : ∃ u ∈ H.IsNormAbsExistsPred8, (fun y => (u y)⁻¹) ∈ H.IsNormAbsExistsPred8 ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ γ', IsMatrixLinearEqPred634 H.L H.y₀ γ' → matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → arithmeticAction γ (submoduleMatrixMatrixDef_2 φ *ᵥ x) = submoduleMatrixMatrixDef_2 φ *ᵥ arithmeticAction γ' x ∧
      u (arithmeticAction γ' x) * D.detDef_26 (IsAbsPropPred2 D γ) (submoduleMatrixMatrixDef_2 φ *ᵥ x) = H.detDef_26 (IsAbsPropPred2 H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.MatrixLinearNs1498) (a' : H.MatrixLinearNs1498) z z' y,
      (submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ a'.sumDef_266 z' = a.sumDef_266 z → (∀ j, 0 ≤ (z' j).im) → H.SchemesCurvesNs116 (a'.sumDef_266 z') x y →
        u y * D.detDef_26 (D.e2 (a.sumDef_266 z)) (submoduleMatrixMatrixDef_2 φ *ᵥ x) = H.detDef_26 (H.e2 (a'.sumDef_266 z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := matrix_linear_eq_zero_lem_1542 s' s b
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := IsSuppProdMemPred h cn k
  have matrixLinearDef_184 : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, core_arithmetic_eq_lem_20322, fun x m => ⟨(wittMvpolyPolyDef_84 x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((card_abs_eq_lem_4 D 3).1 γ).1 g
    have i : artinGaloisDef_1108 ℝ γ * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * artinGaloisDef_1108 ℝ γ' := by rw [← matrixLinearDef_906, ← matrixLinearDef_906, ← matrix_eq_lem_2850, e, matrix_eq_lem_2850]
    obtain ⟨G, l⟩ := h.IsCoreArithmeticEqPred2272.lift cn rfl matrixLinearDef_184 (ideal_prime_eq_zero_lem sum_eq_lem_2258 s' b.2.1 b.2.2.1 g e fun _ => CombinatoricsGraphNs1064.Y.polynomial_rings_ne_zero_lem_158 g')
    obtain ⟨G', l'⟩ := (det_norm_ne_zero_lem_6 (closed_abs_eq_lem_4 matrix_linear_mem_lem_1212)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (ideal_prime_eq_zero_lem (φ := 1) sum_eq_lem_2258 s (by simp) (by simp) g (by simp) fun _ => CombinatoricsGraphNs1064.Y.polynomial_rings_ne_zero_lem_158 a.1)
    obtain rfl : G' = artinGaloisDef_1108 ℝ γ := by simpa using l'.IsSumEqZeroPred24.1
    obtain rfl : G = artinGaloisDef_1108 ℝ γ := sub_eq_zero.1 (un _ (fun T t => matrix_eq_lem_2072 (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.IsSumEqZeroPred24.1))
    have c := (wittMvpolyPolyDef_84 x m).2.2 _ (arithmeticAction γ' x) (det_eq_lem_268 l'.mvpoly_poly_tot_deg_exists_lem_18.1.1) (complexAnalyticDef_112 ⟨i, mulVec_zero _⟩ x ▸ combinatorics_graph_eq_lem_684 l'.mvpoly_poly_tot_deg_exists_lem_18.1 (h.mem x m))
    rw [matrix_eq_lem_1990, matrix_eq_lem_1990, ← add_zero (submoduleMatrixMatrixDef_2 φ *ᵥ x), c, add_zero]
    exact ⟨matrix_linear_eq_zero_lem_964 i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (submoduleMatrixMatrixDef_2 φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.SchemesCurvesNs116 (a'.sumDef_266 (t • z')) x y → IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 (t • z))) (submoduleMatrixMatrixDef_2 φ *ᵥ x + 0) (submoduleMatrixMatrixDef_2 φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, polynomial_rings_eq_lem_5634, ← e, ← mulVec_smul, ← polynomial_rings_eq_lem_5634]; exact (matrix_sum_eq_zero_lem s' s b k.1).2 k
    have := h.IsCoreArithmeticEqPred2272.cont_has_deriv_mem_of_compact_lem cn rfl matrixLinearDef_184 (G := fun t => D.e2 (a.sumDef_266 ((t : ℂ) • z))) (e ▸ polynomial_rings_eq_lem_616 a z :) (polynomial_rings_eq_lem_616 a' z') m fun t t0 =>
      ⟨CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 (D := D) core_arithmetic_mem_lem_478 a _, CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 core_arithmetic_mem_lem_478 a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (CombinatoricsGraphNs1064.P.norm_mem_lem _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (wittMvpolyPolyDef_84 x m).2.2 _ y (CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 core_arithmetic_mem_lem_478 a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem polynomial_rings_exists_of_matrix_lem_10 (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) (red : IsArtinGaloisExistsPred504) (IsProdLePred14 : F.IsAbsLtPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (bp : CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30) (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred)
    (fg : IsNormExistsPred60) (schemes_curves_eq_of_prime_lem_6 : IsDetAbsExistsPred4) (D H : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : IsPolynomialRingsNeZeroPred D) (s' : IsPolynomialRingsNeZeroPred H) (b : IsMatrixPrimeNormExistsPred4 H D φ N X) :
    ∃ j : IsPolynomialRingsEqPred490 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.ComplexAnalyticNs154 j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M', ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ') →
      D.ArtinGaloisNs1316 M w f → H.ArtinGaloisNs1316 M' (D.n / H.n * w) fun y => j y ^ w * f (coreArithmeticDef_224 φ y)) ∧ ∀ M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ M' k f,
        CoreArithmeticNs40 D M w z Δ → 0 < M' → H.ArtinGaloisNs1316 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 φ y) := by
  obtain ⟨h, e0, -⟩ := matrix_linear_eq_zero_lem_1542 s' s b
  obtain ⟨u, u1, ⟨-, MatrixLinearNs2538, matrix_linear_eq_lem_2250, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := matrix_linear_prop_of_matrix_lem s' s b cn k sum_eq_lem_2258
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M' → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.ArtinGaloisNs1316 M w f → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ M', ∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M', matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → ∀ y ∈ H.X,
      u (arithmeticAction γ' y) ^ w * f (submoduleMatrixMatrixDef_2 φ *ᵥ arithmeticAction γ' y) = H.detDef_26 (IsAbsPropPred2 H γ') y ^ (e * w) * (u y ^ w * f (submoduleMatrixMatrixDef_2 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (wittMvpolyPolyDef_84 y m).2.1 γ (lm d g) γ' (((card_abs_eq_lem_4 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (submoduleMatrixMatrixDef_2 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have polynomial_rings_iff_lem_218 : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M', ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ') → D.ArtinGaloisNs1316 M w f →
      H.ArtinGaloisNs1316 M' (e * w) fun y => u y ^ w * f (coreArithmeticDef_224 φ y) := fun M M' w f d l a => ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 H).mul_mem (pow_mem u1 w)
        (h.IsNormAbsExistsPred8 k a.1)) fun y _ => by simp [coreArithmeticDef_224, submoduleMatrixMatrixDef_2], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (wittMvpolyPolyDef_84 y m).1, u1.1, polynomial_rings_iff_lem_218, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, MatrixLinearNs328, LinearRecurrenceNs110, polynomial_rings_lt_lem_158, -⟩ := E.pos
  obtain ⟨c, schemes_curves_eq_of_prime_lem_6⟩ := schemes_curves_eq_of_prime_lem_6 D.n
  obtain ⟨q, q0, -, schemes_curves_eq_of_prime_lem_6⟩ := schemes_curves_eq_of_prime_lem_6 D H φ (N + X + (matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs) le_rfl s s' ⟨MatrixLinearNs2072.matrix_linear_eq_lem_4126 b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (MatrixLinearNs1982.polynomial_rings_prop_lem_952 (mul_pos MatrixLinearNs328 q0) (LinearRecurrenceNs110.mul_right q)) (mul_pos e0 polynomial_rings_lt_lem_158) (fun i => MatrixLinearNs2118.core_arithmetic_iff_lem_556.2 (polynomial_rings_iff_lem_218 M _ w _ LinearRecurrenceNs110
    (fun γ' g => (schemes_curves_eq_of_prime_lem_6 M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.polynomial_rings_iff_lem_218 i))) fun k f F => ?_).2 _ _ k f
      (MatrixLinearNs1982.polynomial_rings_prop_lem_952 (mul_pos three_pos M0) (dvd_mul_right _ _)) (MatrixLinearNs2118.core_arithmetic_iff_lem_556.2 (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := wittSubspaceDef_24 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := closed_eq_lem_28 s' s b
  obtain ⟨𝒞, f1, f2, linear_recurrence_eq_lem_228⟩ := CombinatoricsGraphNs1064.Y.matrix_linear_exists_lem_316 red IsProdLePred14 cn h_step_hyp_5834 bp D (M * K) _ _ (mul_pos MatrixLinearNs328 K0) n
  rw [ws] at f2 linear_recurrence_eq_lem_228
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, submoduleMatrixMatrixDef_2 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (submoduleMatrixMatrixDef_2 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, linear_recurrence_eq_lem_476, CoreArithmeticNs3954, ε, ε0, G2⟩ := linear_recurrence_eq_lem_228 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((submoduleMatrixMatrixDef_2 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (submoduleMatrixMatrixDef_2 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.matrix_linear_exists_lem_198.1
    have c2 : (submoduleMatrixMatrixDef_2 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, val_fld_3528, O, -, IsMvpolyPolyIdealExistsPred44, -, ConvexMeasureNs388⟩ := coreArithmeticDef_1672 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := ConvexMeasureNs388 _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((core_arithmetic_eq_lem_4782 H).1 _ mvpoly_poly_coeff_le_lem_62).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) IsMvpolyPolyIdealExistsPred44))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := abs_le_of_matrix_lem_4 (E.int _ k₀ _ (mul_pos MatrixLinearNs328 K0) (PolynomialRingsNs1568.K.mvpoly_poly_weighted_homog_eq_lem_16 CoreArithmeticNs3954 w))
    refine ⟨|T| * ((|MatrixLinearNs2538| * (1 + |R|) ^ matrix_linear_eq_lem_2250) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, core_arithmetic_le_lem_5742, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have core_arithmetic_eq_lem_2118 := (matrix_sum_eq_zero_lem s' s b m).1 (p1 ▸ tr :)
    have mvpoly_poly_eq_lem_1986 := G2 _ x1 _ _ i0 tr
    have polynomial_rings_eq_lem_4406 := congrArg norm ((div_eq_iff (wittMvpolyPolyDef_84 x core_arithmetic_le_lem_5742).1).2 ((wittMvpolyPolyDef_84 x core_arithmetic_le_lem_5742).2.2 a a' _ _ y p1 (p2 i0) core_arithmetic_eq_lem_2118))
    have polynomial_rings_eq_lem_3516 : ‖(u x)⁻¹‖ ≤ |MatrixLinearNs2538| * (1 + |R|) ^ matrix_linear_eq_lem_2250 := (core_arithmetic_eq_lem_20322 x core_arithmetic_le_lem_5742).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have polynomial_rings_exists_lem_690 := hC _ tr.1
    rw [← t2 x core_arithmetic_le_lem_5742 (IsMvpolyPolyIdealExistsPred44 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 val_fld_3528).trans_le (p2 i0 j)) core_arithmetic_eq_lem_2118, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← polynomial_rings_eq_lem_4406, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have ConvexMeasureNs1902 := norm_nonneg (D.detDef_26 (D.e2 (a.sumDef_266 fun j => I * t j)) (submoduleMatrixMatrixDef_2 φ *ᵥ x))
    generalize ‖D.detDef_26 _ _‖ = J at mvpoly_poly_eq_lem_1986 ConvexMeasureNs1902 ⊢
    have core_arithmetic_le_lem_4402 : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (submoduleMatrixMatrixDef_2 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ linear_recurrence_eq_lem_476.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) linear_recurrence_eq_lem_476.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) mvpoly_poly_eq_lem_1986 w).trans ((norm_pow _ _).ge.trans (polynomial_rings_exists_lem_690.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [MatrixLinearNs2372.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4402 (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) polynomial_rings_eq_lem_3516 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((card_abs_eq_lem_4 H 3).1 _).1 g').1
  have := (hC a ha _ (CombinatoricsGraphNs1064.Y.polynomial_rings_ne_zero_lem_158 i m) (((wittMvpolyPolyDef_84 y m).2.1 γ (lm (LinearRecurrenceNs110.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.detDef_26 (IsAbsPropPred2 H γ') y ^ (e * w) • u y ^ w • z (submoduleMatrixMatrixDef_2 φ *ᵥ y) from funext fun j =>
    law M w _ LinearRecurrenceNs110 (E.polynomial_rings_iff_lem_218 j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn i m).1)) k)
omit s' s b
variable (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) (red : IsArtinGaloisExistsPred504) (IsProdLePred14 : F.IsAbsLtPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (bp : CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30) (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred)
  (fg : IsNormExistsPred60) (schemes_curves_eq_of_prime_lem_6 : IsDetAbsExistsPred4)
include cn k sum_eq_lem_2258 red IsProdLePred14 h_step_hyp_5834 bp sl coreArithmeticDef_1672 fg schemes_curves_eq_of_prime_lem_6
theorem polynomial_rings_eq_lem_1016 : IsCoreArithmeticExistsPred442 := fun D H φ N X s s' b => (polynomial_rings_exists_of_matrix_lem_10 cn k sum_eq_lem_2258 red IsProdLePred14 h_step_hyp_5834 bp sl coreArithmeticDef_1672 fg schemes_curves_eq_of_prime_lem_6 D H φ N X s s' b).imp fun _ => And.right
theorem artin_galois_prop_lem_2776 : IsAbsExistsPred218 := fun n => (schemes_curves_eq_of_prime_lem_6 n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := polynomial_rings_exists_of_matrix_lem_10 cn k sum_eq_lem_2258 red IsProdLePred14 h_step_hyp_5834 bp sl coreArithmeticDef_1672 fg schemes_curves_eq_of_prime_lem_6 D H φ N N s s' b
  exact ⟨q, j, q0, witt_subspace_eq_lem_336, core_arithmetic_eq_lem_9840, mvpolyPolyDef_950, fun M w f F => prop_fld_68 _ _ w f (dvd_mul_right 3 M) (t M) (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 F (dvd_mul_left _ _)), prop_fld_1064⟩
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
