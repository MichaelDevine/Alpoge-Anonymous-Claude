module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart7
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearMem
public import Proofs.PolynomialRings.PolynomialRingsNs260MvpolyPolyAbs
public import Proofs.CombinatoricsGraph.AbelianHeightsMvpolyPolyDeriv
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def PolynomialRingsNs1976.matrixLinearDef_24 {M : ℕ} (N : PolynomialRingsNs1976 g M) (y : combinatoricsGraphDef_64 g) (w₀ : matrixDef_596 g → ℂ) :
    Set ℂ :=
  {v | ∃ x : absDef_104 g, (∀ i, (N.sum_eq_lem_32 i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def PolynomialRingsNs1976.matrixLinearDef_808 {M : ℕ} (N : PolynomialRingsNs1976 g M) (y : combinatoricsGraphDef_64 g) (j : ℕ)
    (w₀ : matrixDef_596 g → ℂ) : ℂ :=
  if hf : (N.matrixLinearDef_24 y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem matrix_linear_mem_lem_2474 {M : ℕ} (N : PolynomialRingsNs1976 g M) (i : matrixDef_596 g) :
    N.sum_eq_lem_32 i ∈ polynomialRingsDef_704 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (matrix_linear_mem_lem_1004 M a)) _

private theorem mvpoly_poly_mem_lem_226 {M : ℕ} (N : PolynomialRingsNs1976 g M) (p : MvPolynomial (matrixDef_596 g) ℂ) :
    MvPolynomial.aeval N.sum_eq_lem_32 p ∈ polynomialRingsDef_704 g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (matrix_linear_mem_lem_2474 N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : PolynomialRingsNs1976 g M) (P : Polynomial (MvPolynomial (matrixDef_596 g) ℂ))
    {F : combinatoricsGraphDef_64 g} (hF : F ∈ polynomialRingsDef_704 g M) :
    P.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F ∈ polynomialRingsDef_704 g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (mvpoly_poly_mem_lem_226 N _) (Subalgebra.pow_mem _ hF n)

private theorem mvpoly_poly_eq_lem_2342 {M : ℕ} (N : PolynomialRingsNs1976 g M) (p : MvPolynomial (matrixDef_596 g) ℂ)
    (x : absDef_104 g) : (MvPolynomial.aeval N.sum_eq_lem_32 p).1 x = MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 x) p := by
  change MatrixLinearNs2920.value_2 x (MvPolynomial.aeval N.sum_eq_lem_32 p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem mvpoly_poly_eq_lem_1846 {M : ℕ} (N : PolynomialRingsNs1976 g M) (P : Polynomial (MvPolynomial (matrixDef_596 g) ℂ))
    (F : combinatoricsGraphDef_64 g) (x : absDef_104 g) :
    (P.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.sum_eq_lem_32 i).1 x)).eval (F.1 x) := by
  have h : (MatrixLinearNs2920.value_2 x).toRingHom.comp (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom =
      MvPolynomial.eval fun i => (N.sum_eq_lem_32 i).1 x := RingHom.ext fun p => mvpoly_poly_eq_lem_2342 N p x
  change (MatrixLinearNs2920.value_2 x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : PolynomialRingsNs1976 g M) {F : combinatoricsGraphDef_64 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F) :
    ∃ P : Polynomial (MvPolynomial (matrixDef_596 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F = 0 := by
  obtain ⟨p, hp, h_step_hyp_43114⟩ := hF
  have hind : AlgebraicIndependent ℂ N.sum_eq_lem_32 := N.polynomial_rings_eq_lem_1436
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) (combinatoricsGraphDef_64 g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, h_step_hyp_43114]

private theorem mvpoly_poly_ne_zero_lem_236 {M : ℕ} (N : PolynomialRingsNs1976 g M) {F : combinatoricsGraphDef_64 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (matrixDef_596 g) ℂ, q ≠ 0 ∧
      ∀ x : absDef_104 g, MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, h_step_hyp_56518⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_step_hyp_56518
    exact (mul_eq_zero.1 h_step_hyp_56518).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx h_ne_zero_hyp_1302 => hx ?_⟩
  have h := mvpoly_poly_eq_lem_1846 N Q F x
  rw [hQF, h_ne_zero_hyp_1302, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem mvpoly_poly_deriv_ne_zero_lem_20 {M : ℕ} (N : PolynomialRingsNs1976 g M) {F : combinatoricsGraphDef_64 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F) :
    ∃ P : Polynomial (MvPolynomial (matrixDef_596 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (matrixDef_596 g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, h_step_hyp_56518⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, h_step_hyp_56518, rfl⟩
  obtain ⟨P, hP, h_step_hyp_56518, h_mem_hyp_3346⟩ := Nat.find_spec hex
  refine ⟨P, hP, h_step_hyp_56518, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.sum_eq_lem_32) := N.polynomial_rings_eq_lem_1436
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h_step_hyp_56518
    have h0 : P.coeff 0 = 0 := hinj (h_step_hyp_56518.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem deriv_eq_of_mvpoly_poly_lem_214 (D : Derivation ℂ (combinatoricsGraphDef_64 g) (combinatoricsGraphDef_64 g)) (f : matrixDef_596 g → combinatoricsGraphDef_64 g)
    (P : MvPolynomial (matrixDef_596 g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem mvpoly_poly_deriv_eq_lem_70 {M : ℕ} (N : PolynomialRingsNs1976 g M) (D : Derivation ℂ (combinatoricsGraphDef_64 g) (combinatoricsGraphDef_64 g))
    (P : Polynomial (MvPolynomial (matrixDef_596 g) ℂ)) (z : combinatoricsGraphDef_64 g) :
    D (P.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.sum_eq_lem_32 (MvPolynomial.pderiv i a)) * D (N.sum_eq_lem_32 i) := by
  have diff_deriv_eq_lem_12 : P.derivative.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.sum_eq_lem_32 a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [diff_deriv_eq_lem_12, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, deriv_eq_of_mvpoly_poly_lem_214, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mvpoly_poly_ne_zero_lem_228 {M : ℕ} (N : PolynomialRingsNs1976 g M)
    (halg : ∀ F ∈ polynomialRingsDef_704 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F) (f : Frame g M)
    (hf : combinatoricsGraphDef_520 M f ≠ 0) : ∃ q : MvPolynomial (matrixDef_596 g) ℂ, q ≠ 0 ∧
      ∀ x : absDef_104 g, MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 x) q ≠ 0 → (MatrixLinearNs2920.matrixDetDerivDef N.sum_eq_lem_32).1 x ≠ 0 := by
  have hθ : ∀ s, matrixSumMatrixDef_10 M (f s) ∈ polynomialRingsDef_704 g M := fun s => Algebra.subset_adjoin (matrix_linear_mem_lem_1004 M _)
  choose P _ hPz h_eq_hyp_4996 using fun s => mvpoly_poly_deriv_ne_zero_lem_20 N (halg _ (hθ s))
  choose q polynomial_rings_eq_lem_1442 hq using fun s => mvpoly_poly_ne_zero_lem_236 N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (h_eq_hyp_4996 s)
  obtain ⟨q₀, h_ne_hyp_298, hq₀⟩ := mvpoly_poly_ne_zero_lem_236 N (halg _ (Algebra.subset_adjoin (matrix_linear_mem_lem_1772 M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero h_ne_hyp_298 (Finset.prod_ne_zero_iff.2 fun s _ => polynomial_rings_eq_lem_1442 s), fun x hx matrix_eq_zero_lem_168 => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : matrixDef_596 g → combinatoricsGraphDef_64 g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom (matrixSumMatrixDef_10 M (f s))
  let c : Matrix (matrixDef_596 g) (matrixDef_596 g) (combinatoricsGraphDef_64 g) := Matrix.of fun s i =>
    -((P s).sum fun n a => matrixSumMatrixDef_10 M (f s) ^ n * MvPolynomial.aeval N.sum_eq_lem_32 (MvPolynomial.pderiv i a))
  have h_eq_hyp_8270 : Matrix.diagonal e * Matrix.of (fun s t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M (f s))) =
      c * Matrix.of (fun i t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (N.sum_eq_lem_32 i)) := by
    refine Matrix.ext fun s t => ?_
    have h := mvpoly_poly_deriv_eq_lem_70 N (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1)) (P s) (matrixSumMatrixDef_10 M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have core_arithmetic_eq_lem_15176 := congrArg (MatrixLinearNs2920.value_2 x) (congrArg Matrix.det h_eq_hyp_8270)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at core_arithmetic_eq_lem_15176
  change _ * (MatrixLinearNs2920.matrixDetDerivDef fun s => matrixSumMatrixDef_10 M (f s)).1 x = _ * (MatrixLinearNs2920.matrixDetDerivDef N.sum_eq_lem_32).1 x at core_arithmetic_eq_lem_15176
  rw [matrix_eq_zero_lem_168, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at core_arithmetic_eq_lem_15176
  rcases core_arithmetic_eq_lem_15176 with ⟨s, -, hs⟩ | h_le_hyp_8698
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change MatrixLinearNs2920.value_2 x (cardDef_72 fun s => matrixSumMatrixDef_10 M (f s)) = 0
    rw [cardDef_72, map_smul, map_mul]
    change _ • (_ * (MatrixLinearNs2920.matrixDetDerivDef fun s => matrixSumMatrixDef_10 M (f s)).1 x) = 0
    rw [h_le_hyp_8698, mul_zero, smul_zero]

private theorem matrix_linear_ne_zero_lem_142 {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∃ f : Frame g M, combinatoricsGraphDef_520 M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := matrix_exp_norm_le_lem_8 g hL.core_arithmetic_lt_lem_192
  obtain ⟨C, hC, h_abs_le_hyp_124⟩ := hK M hL.nat_deg_exists_lem_2 hL.core_arithmetic_eq_lem_1726
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.core_arithmetic_prop_lem_2412 le_rfl (IsMatrixSumLePred2 t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (h_abs_le_hyp_124 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, matrixDetMatrixDef_8 M (Γ.act (IsMatrixSumLePred2 t)) f ≠ 0 := by
    by_contra! H
    rw [show matrixDetMatrixDef_8 M (Γ.act (IsMatrixSumLePred2 t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := combinatorics_graph_eq_of_matrix_lem_146 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := combinatorics_graph_eq_lem_4014 M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem polynomial_rings_ne_zero_lem_230 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, combinatoricsGraphDef_520 M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 => matrix_linear_ne_zero_lem_142 (hL M hM prop_fld_1538 h4)⟩

theorem PolynomialRingsNs1976.mvpoly_poly_diff_on_exists_lem_2 {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∀ (N : PolynomialRingsNs1976 g M) (y : combinatoricsGraphDef_64 g), y ∈ polynomialRingsDef_704 g M →
      ∃ (δ : MvPolynomial (matrixDef_596 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.matrixLinearDef_24 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.matrixLinearDef_808 y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.matrixLinearDef_808 y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ polynomialRingsDef_704 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.sum_eq_lem_32)) F :=
    fun F hF => PolynomialRingsNs1976.matrix_linear_mem_lem_1660 hL N F hF
  obtain ⟨δ₀, hδ₀, h_step_hyp_2004⟩ := PolynomialRingsNs1976.tendsto_exists_of_mvpoly_poly_lem hL N
  obtain ⟨C, D, hCD⟩ := PolynomialRingsNs1976.norm_le_lem_898 hL N y hy
  obtain ⟨f, hf⟩ := matrix_linear_ne_zero_lem_142 hL
  obtain ⟨matrix_eq_lem_1980, h_step_hyp_27504, h_le_hyp_12064⟩ := mvpoly_poly_ne_zero_lem_228 N halg f hf
  obtain ⟨P, hP0, h_step_hyp_38010, h_eq_hyp_4996⟩ := mvpoly_poly_deriv_ne_zero_lem_20 N (halg y hy)
  obtain ⟨core_arithmetic_eq_lem_23704, hqd0, h_step_hyp_9328⟩ := mvpoly_poly_ne_zero_lem_236 N (halg _ (eval₂_mem N P.derivative hy)) h_eq_hyp_4996
  have hδ : δ₀ * P.leadingCoeff * core_arithmetic_eq_lem_23704 * matrix_eq_lem_1980 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) h_step_hyp_27504
  have hUf : ∀ w₀ : matrixDef_596 g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * core_arithmetic_eq_lem_23704 * matrix_eq_lem_1980) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ core_arithmetic_eq_lem_23704 ≠ 0 ∧ MvPolynomial.eval w₀ matrix_eq_lem_1980 ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have h_le_hyp_5670 : ∀ w₀, N.matrixLinearDef_24 y w₀ = IsMvpolyPolyDerivEventuallyPred (fun x i => (N.sum_eq_lem_32 i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [PolynomialRingsNs1976.matrixLinearDef_24, IsMvpolyPolyDerivEventuallyPred, Set.mem_ofPred_eq, funext_iff]
  have hU := mvpoly_poly_abs_ne_zero_lem_22 hδ
  obtain ⟨K, hK, hdiff⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_92 (fun x i => (N.sum_eq_lem_32 i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← mvpoly_poly_eq_lem_1846 N P y x, h_step_hyp_38010]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← mvpoly_poly_eq_lem_1846 N P.derivative y x]; exact h_step_hyp_9328 x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, h_diff_on_diff_hyp_28, h_ne_zero_hyp_1598, hψ⟩ := MatrixLinearNs2920.matrix_linear_mem_of_diff_on_diff_lem N.sum_eq_lem_32 x (h_le_hyp_12064 x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => MatrixLinearNs2920.extend_2 y (ψ v), fun v core_arithmetic_eq_lem_15176 =>
        (MatrixLinearNs2920.diff_prop_lem_32 y (hψ v core_arithmetic_eq_lem_15176).1).comp_differentiableWithinAt v (h_diff_on_diff_hyp_28 v core_arithmetic_eq_lem_15176), ?_, ?_⟩
      · change MatrixLinearNs2920.extend_2 y (ψ fun i => (N.sum_eq_lem_32 i).1 x) = y.1 x
        rw [h_ne_zero_hyp_1598]
        exact MatrixLinearNs2920.matrix_linear_eq_lem_10724 y x
      · intro u hu
        obtain ⟨hu', h_integrable_hyp_66⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext h_integrable_hyp_66, (MatrixLinearNs2920.matrix_linear_eq_lem_10724 y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := h_step_hyp_2004 w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (matrix_linear_mem_lem_2474 N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (IsMvpolyPolyDerivEventuallyPred (fun x i => (N.sum_eq_lem_32 i).1 x) y.1 w₀).Finite → (N.matrixLinearDef_24 y w₀).Finite :=
    fun w₀ hf => by rw [h_le_hyp_5670]; exact hf
  have htf : ∀ w₀ (h1 : (N.matrixLinearDef_24 y w₀).Finite) (hf : (IsMvpolyPolyDerivEventuallyPred (fun x i => (N.sum_eq_lem_32 i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, h_le_hyp_5670]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [PolynomialRingsNs1976.matrixLinearDef_808, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [PolynomialRingsNs1976.matrixLinearDef_808, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v core_arithmetic_eq_lem_15176
      rw [Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
      obtain ⟨x, hx, rfl⟩ := core_arithmetic_eq_lem_15176
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.sum_eq_lem_32 i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.sum_eq_lem_32 i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := card_norm_le_lem_40 _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem PolynomialRingsNs1976.mvpoly_poly_diff_on_exists_lem (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : PolynomialRingsNs1976 g M) (y : combinatoricsGraphDef_64 g), y ∈ polynomialRingsDef_704 g M →
      ∃ (δ : MvPolynomial (matrixDef_596 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.matrixLinearDef_24 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.matrixLinearDef_808 y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.matrixLinearDef_808 y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 => PolynomialRingsNs1976.mvpoly_poly_diff_on_exists_lem_2 (hL M hM prop_fld_1538 h4)⟩

end Arithmetic2.AbelianHeights
