import Proofs.LinearRecurrence.MatrixLinearNs1452MatrixDetSum
import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticNs226
import Proofs.PolynomialRings.MatrixLinearNs1452SuppCoeffNorm
import Proofs.CombinatoricsGraph.MatrixLinearNs1452CombinatoricsGraphNs1094

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1452 PolynomialRingsNs274 MvPolynomial
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l R : ℕ} {H : ArtinGaloisNs1828 n l} (σ : Std H) (s : Sc R H.L)
include σ
theorem card_le_lem_464 : (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset.card ≤ n ^ n := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.univ.image H.wt) (fun ω b => ω (H.wt b))
    (fun ω u => by simpa using fun b => (σ.abs_mem_lem_18 (σ.linear_recurrence_eq_lem_390.mem_toFinset.1 u)).1 _ ⟨b, rfl⟩) fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b).trans ?_
  simpa using Nat.pow_le_pow_left ((Finset.card_image_le (f := H.wt)).trans_eq (Finset.card_fin n)) n
include s
theorem linear_recurrence_le_lem_74 {y : IsPolynomialRingsEqPred490 n ℂ} {t ρ} (h : CoreArithmeticNs42 H y t) (r : ∀ i, ‖y i‖ = ρ) (a) : ‖matrix_det_sum_eq_lem (H.wt a) t‖ ≤ R ^ 3 * ρ := by
  have γ := (ArtinGaloisNs1838.MatrixLinearNs2294.convexMeasureDef_464 σ).1.toArtinGaloisNs636
  obtain ⟨g, g1, p, -, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.matrix_linear_exists_lem_162 g1
  have h1 := submodule_eq_zero_lem_20 p2
  rw [matrix_linear_eq_lem_7996, core_arithmetic_ne_zero_lem_70] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L ℂ y))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.matrix_linear_le_lem_1216 g1).1 y) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (abs_mem_lem_186 h1 i a a (by simp [IsAbsLtPred38])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  obtain ⟨k, e⟩ := eigenvalue_mem_ball (A := ad H.L ℂ y) (μ := matrix_det_sum_eq_lem (H.wt a) t) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
    rw [charpoly_toLin', Polynomial.IsRoot, Polynomial.eval_eq_sum_range]; exact h2))
  have abelianHeightsDef_526 : 0 ≤ ρ := r a ▸ norm_nonneg _
  have nR : (n : ℝ) ≤ R := Nat.cast_le.2 s.1
  have matrix_linear_le_lem_2338 : ∀ (f : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ i, f i ≤ B) → ∑ i, f i ≤ R * B := fun f B b c =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans (by simpa using mul_le_mul_of_nonneg_right nR b)
  refine (norm_le_of_mem_closedBall e).trans ((Finset.add_sum_erase _ (‖ad H.L ℂ y k ·‖) (Finset.mem_univ k)).le.trans
    ((matrix_linear_le_lem_2338 _ (R * (ρ * R)) (by positivity) fun j => ?_).trans_eq (by ring)))
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (matrix_linear_le_lem_2338 _ _ (by positivity) fun i => ?_)
  rw [Matrix.smul_apply, norm_smul, r, map_apply, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.2 i k j) abelianHeightsDef_526
theorem linear_recurrence_prop_of_mvpoly_poly_lem_14 (b : ContainsSpecialLinear R) {Ψ : MvPolynomial (Option (Fin l)) (MvPolynomial (Fin n) ℤ)} (ex : ∀ y : IsPolynomialRingsEqPred490 n ℂ, ∃ t, CoreArithmeticNs42 H y t)
    (key : ∀ (y : IsPolynomialRingsEqPred490 n ℂ) t, CoreArithmeticNs42 H y t → MvPolynomial.map (eval₂Hom (Int.castRingHom ℂ) y) Ψ = ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t) :
    ∀ Q ∈ Ψ.coeffs, Q.totalDegree ≤ PolynomialRingsNs922 R 3 ∧ ∀ m, |Q.coeff m| ≤ PolynomialRingsNs922 R 3 := fun Q u => by
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
  have h := core_arithmetic_le_lem_5504 b
  have c := ((card_le_lem_464 σ).trans (core_arithmetic_le_lem_3978 b s).2.2.2.2.1).trans (combinatorics_graph_le_lem_170 h)
  have w := fun ω (u : ω ∈ (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset) k => (σ.abs_mem_lem_18 (σ.linear_recurrence_eq_lem_390.mem_toFinset.1 u)).1 _ (σ.base.1 k)
  generalize (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset = S at *
  have ArtinGaloisNs1956 : (99 : ℝ) ≤ R := by exact_mod_cast h
  have lR : (l : ℝ) ≤ R := Nat.cast_le.2 ((card_le_lem_6 σ).trans s.1)
  obtain ⟨p, q⟩ := submodule_mem_lem_284 (Q := MvPolynomial.map (Int.castRingHom ℂ) (Ψ.coeff m)) (C := (R ^ 5) ^ S.card) (d := S.card) fun ρ r y e => by
    obtain ⟨t, f⟩ := ex y
    rw [eval_map, ← coe_eval₂Hom, ← coeff_map, key y t f, ← mul_pow]
    by_cases z : m ∈ (ConvexMeasureNs736 S t).support
    swap
    · rw [notMem_support_iff.1 z, norm_zero]; positivity
    refine le_trans (by simp) (supp_coeff_norm_le_lem zero_le_one (fun x a => ?_) z)
    rw [ConvexMeasureNs736, map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω u => ?_
    rw [map_sub, map_sum, eval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (a _).le ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (R ^ 3 * ρ) fun k _ => ?_))).trans ?_)
    · obtain ⟨i, v⟩ := w ω u k
      simpa [a, ← v] using linear_recurrence_le_lem_74 σ s f e i
    have : (1 : ℝ) ≤ R ^ 3 * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) r
    rw [Finset.card_fin, nsmul_eq_mul, show (R : ℝ) ^ 5 * ρ = R * R * (R ^ 3 * ρ) by ring]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ R * R by nlinarith) (zero_le_one.trans this)]
  rw [totalDegree, support_map_of_injective _ Int.cast_injective] at p
  rw [support_map_of_injective _ Int.cast_injective] at q
  refine ⟨p.trans (c.trans (polynomial_rings_le_lem_1484 (by omega) R)), fun k => (em (k ∈ (Ψ.coeff m).support)).elim (fun z => ?_) fun z => by simp [notMem_support_iff.1 z]⟩
  have := q k z
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  exact le_trans (b := (((R ^ 5) ^ S.card : ℕ) : ℤ)) (by exact_mod_cast this) (Nat.cast_le.2 ((artin_galois_le_of_nat_deg_lem (((artin_galois_le_of_nat_deg_lem (a := R) (b := 5) le_self_add (by omega)).trans (polynomial_rings_le_lem_388 1)).trans
    le_self_add) (c.trans le_self_add)).trans (combinatorics_graph_eq_lem_2142 2).le))
theorem coreArithmeticDef_2400 (h : 99 ≤ R) : ∃ S : Finset (CoreArithmeticNs1920 n ℚ), (∀ δ ∈ S, ∀ i j, PolynomialRingsNs410 (PolynomialRingsNs922 R 6) (δ i j)) ∧
    ∀ g, Lie.MatrixLinearNs34 H.L g → ∃ δ ∈ S, ∃ k ∈ G H ⊤ ⊤, g = k * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ := by
  classical
  choose D δ a1 a2 a3 using den σ s s h
  have r : 2 ≤ PolynomialRingsNs922 R 2 := le_trans (by omega) (polynomial_rings_le_lem_384 2 R)
  have k : ∀ {z}, MatrixLinearNs1892 R (R ^ 5) z → PolynomialRingsNs410 (PolynomialRingsNs922 R 2) (z : ℚ) := fun a =>
    polynomial_rings_le_of_abs_lem_8 (by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 (le_trans a (combinatorics_graph_le_lem_170 h (k := 5)))) (one_le_two.trans r)
  refine ⟨Finset.univ.image fun r => of fun i j => (D r : ℚ)⁻¹ * δ r i j, fun _ u i j => ?_, fun g u => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 u
    exact combinatorics_graph_le_lem_1108 4 2 ▸ card_sum_le_lem_134 (K.MatrixLinearNs2644.poly_coeff_nat_deg_ne_zero_lem (k (a1 t))) (k (a2 t i j)) r
  obtain ⟨γ, γ', μ⟩ := combinatorics_graph_eq_lem_4614 σ s h le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', e⟩ := u.1.exists_right_inv
  obtain ⟨w, d, t, t', q, m⟩ := γ.convexMeasureDef_570 γ' μ (L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 u.2 e) (mul_eq_one_comm.1 e)
  choose r hr using d.1
  obtain ⟨c1, c2⟩ := a3 r ℂ t' (combinatorics_graph_ne_zero_lem_430 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (combinatorics_graph_eq_lem_3132 σ d.2.2 q) γ' fun a => by
    rw [hr, w.symm_apply_apply])
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := MatrixLinearNs2.matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 m
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r), x, x1, ?_⟩
  rw [show CoreArithmeticNs3762.coeff_deg_sum_mem_lem (of fun i j => (D r : ℚ)⁻¹ * δ r i j) = t' from Matrix.ext fun i j => by
    simp [CoreArithmeticNs3762.coeff_deg_sum_mem_lem, show (δ r i j : ℂ) = D r * t' i j from congrFun₂ c2 i j, c1], ← mul_one (x * t'), ← mul_eq_one_comm.1 e, ← mul_assoc,
    mul_assoc x, mul_eq_one_comm.1 core_arithmetic_le_lem_5742, one_mul]

end PureShimuraBounds.MatrixLinearNs1452
