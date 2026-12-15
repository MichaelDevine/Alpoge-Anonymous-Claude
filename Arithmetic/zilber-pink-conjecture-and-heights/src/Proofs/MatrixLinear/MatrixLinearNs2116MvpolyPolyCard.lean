import Proofs.LinearRecurrence.MatrixLinearNs1676ArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearExists
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs2116
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end PureShimuraBounds.MatrixLinearNs2116
namespace PureShimura.CoreArithmeticNs3740
open Matrix
theorem _root_.PureShimuraBounds.MatrixLinearNs2116.matrix_linear_eq_lem_11402 (m : ℕ) : PureShimuraBounds.MatrixLinearNs2116.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyAbsExistsPred12 => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd h_step_hyp_15252 h_step_hyp_29376 heB matrix_linear_eq_lem_6442 heψ hr
  obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774, h_step_hyp_23414, h_step_hyp_38960⟩ := h_step_hyp_15252
  obtain ⟨core_arithmetic_exists_lem_182, norm_le_lem_540, h_le_hyp_14994, h_nat_deg_hyp_84⟩ := h_step_hyp_29376
  obtain ⟨polynomial_rings_eq_lem_5644, h_step_hyp_14030, h_step_hyp_59472, h_step_hyp_33524⟩ := heB
  have h1 : ∀ i j, IsMatrixLinearExistsPred60 witt_subspace_eq_lem_336 (ψ i j) := fun i j => matrix_linear_eq_lem_3374 (h_step_hyp_38960 i j)
  have h2 : ∀ i j, IsMatrixLinearExistsPred60 core_arithmetic_exists_lem_182 (ψ⁻¹ i j) := fun i j => matrix_linear_eq_lem_3374 (h_nat_deg_hyp_84 i j)
  have he : ∀ i j, IsMatrixLinearExistsPred60 polynomial_rings_eq_lem_5644 (e i j) := fun i j => matrix_linear_eq_lem_3374 (h_step_hyp_33524 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_step_hyp_19990, hxy, hex, h_step_hyp_43492, hsum⟩ :=
    matrix_linear_prop_of_matrix_det_lem_38 ψ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 polynomial_rings_eq_lem_774 norm_le_lem_540 hψ hd h1 h2 m e polynomial_rings_eq_lem_5644 h_step_hyp_14030 hrm matrix_linear_eq_lem_6442 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h_step_hyp_13094 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, matrix_sum_eq_lem_176, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_step_hyp_19990]
    · rw [matrix_linear_eq_of_matrix_lem_1114 hψ, neg_neg, hxy]; simp [eq_comm]
  have h_step_hyp_13280 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, matrixMatrixDef_54, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_step_hyp_36580 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have matrix_eq_zero_lem_168 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [matrix_eq_zero_lem_168]
    ext a b
    rw [matrix_linear_eq_of_matrix_lem_1060]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_step_hyp_19990 l l'
    · rw [matrix_linear_eq_of_matrix_lem_1114 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h_step_hyp_13094, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h_step_hyp_13094, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← h_step_hyp_13280]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have matrix_linear_le_lem_238 : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [h_step_hyp_13280]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have h_mem_hyp_2086 : 0 < polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182 * witt_subspace_eq_lem_336 := by positivity
  have h_step_hyp_45578 : polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182 * witt_subspace_eq_lem_336 ≤ (B + 2) ^ (2 * m + 3) := by
    calc polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182 * witt_subspace_eq_lem_336 ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h_step_hyp_13094, h_step_hyp_13280, h_step_hyp_36580, ⟨_, h_mem_hyp_2086, h_step_hyp_45578, fun a j => ?_⟩, ⟨_, h_mem_hyp_2086, h_step_hyp_45578, fun i a => ?_⟩⟩
  · apply matrix_linear_dvd_lem_30 h_mem_hyp_2086
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact matrix_linear_eq_lem_5500 ⟨polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182, by ring⟩ (matrix_linear_prop_of_matrix_lem_244 (x l) ψ (hxi l) h1 j)
    · exact matrix_linear_eq_lem_8264 (matrix_linear_prop_of_matrix_lem_244 (y l) ψ (hyi l) h1 j)
  · apply matrix_linear_dvd_lem_30 h_mem_hyp_2086
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact matrix_linear_eq_lem_5500 ⟨witt_subspace_eq_lem_336, rfl⟩ (hyi l i)
    · exact matrix_linear_eq_lem_5500 (one_dvd _) (hxi l i)
end PureShimura.CoreArithmeticNs3740
namespace PureShimuraBounds.MatrixLinearNs2116
open PureShimura PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18 Matrix Finset Polynomial
def CoreArithmeticNs3006 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem CoreArithmeticNs3006.const (n : ℕ) : CoreArithmeticNs3006 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem CoreArithmeticNs3006.polynomial_rings_eq_lem_6 : CoreArithmeticNs3006 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem CoreArithmeticNs3006.mul (ha : CoreArithmeticNs3006 a f) (hb : CoreArithmeticNs3006 b g) : CoreArithmeticNs3006 (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem CoreArithmeticNs3006.add (ha : CoreArithmeticNs3006 a f) (hb : CoreArithmeticNs3006 b g) : CoreArithmeticNs3006 (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem CoreArithmeticNs3006.pow (n : ℕ) (ha : CoreArithmeticNs3006 a f) : CoreArithmeticNs3006 (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def IsCoreArithmeticLePred110 (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end PureShimuraBounds.MatrixLinearNs2116
namespace PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
open PureShimuraBounds.MatrixLinearNs2116 Matrix Finset Polynomial
theorem _root_.PureShimuraBounds.MatrixLinearNs2116.matrix_det_irred_exists_lem (m d : ℕ) : ∀ c ≥ IsCoreArithmeticLePred110 m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    matrix_linear_le_lem_12 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → MatrixLinearNs1012 ψ a (-a) → Irreducible (minpoly ℚ a) → AbelianHeightsNs490 X ψ → AbelianHeightsNs490 X ψ⁻¹ → AbelianHeightsNs490 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, MatrixLinearNs1610 Q ∧ MatrixLinearNs1012 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ MatrixLinearNs1610 (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), MatrixLinearNs1610 Q → j * R a = R a * j → MatrixLinearNs1012 (R ψ) j (-j) → (∀ i, CoreArithmeticNs90 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + matrix_linear_le_lem_12 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        CoreArithmeticNs96 ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  have s1 : IsAbsExistsPred162 d (2 * d + 3) := matrix_linear_eq_lem_11402 d
  have s2 : IsAbsExistsPred162 m (2 * m + 3) := matrix_linear_eq_lem_11402 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : CoreArithmeticNs3006 (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (CoreArithmeticNs3006.const _).mul (CoreArithmeticNs3006.polynomial_rings_eq_lem_6.mul CoreArithmeticNs3006.polynomial_rings_eq_lem_6)
  have hk : CoreArithmeticNs3006 (IsCoreArithmeticLePred110 m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => prod_mem_of_submodule_lem_12 (hk Y h)
  generalize IsCoreArithmeticLePred110 m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
  rintro c hc ψ a X u rfl hψ u0 polynomialRingsDef_692 ir h_eq_hyp_6418 h_step_hyp_3778 artin_galois_eq_lem_276 ta hu ⟨Q₀, q0, witt_subspace_eq_lem_336⟩
  have d0 : 0 < matrix_linear_le_lem_12 a := ir.natDegree_pos
  have : NeZero (matrix_linear_le_lem_12 a) := ⟨d0.ne'⟩
  have matrixLinearDef_510 : matrix_linear_le_lem_12 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have linear_recurrence_eq_lem_96 := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have polynomial_rings_prop_lem_664 := Nat.factorial_le matrixLinearDef_510
  obtain ⟨C, discrDef_14, IsNormNormLePred⟩ := comp ir artin_galois_eq_lem_276
  obtain ⟨Y₀, sumDef_200, -⟩ := mvpoly_poly_abs_eq_lem_20 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have tensorKronecker : R a * R (IsMatrixCoeffNatDegLtPred a 1) = R (IsMatrixCoeffNatDegLtPred a 1) * R C := by simpa using congrArg R (IsNormNormLePred 1)
  have ideal_norm_ideal_iff_lem : CombinatoricsGraphNs194 (R C) := fun l => by
    have e : ∀ l : Fin (matrix_linear_le_lem_12 a), R (IsMatrixCoeffNatDegLtPred a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← combinatorics_graph_prop_lem_1304]; simp [R, IsMatrixCoeffNatDegLtPred, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← ArtinGaloisNs1956 sumDef_200, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (IsMatrixCoeffNatDegLtPred a 1) = R (IsMatrixCoeffNatDegLtPred a 1) * R C ^ l.1 by
        simpa using mvpoly_poly_eq_lem_416 tensorKronecker (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      ArtinGaloisNs1956 sumDef_200, Matrix.one_mul]
  have hG := q0.pull (ArtinGaloisNs1956 sumDef_200)
  have b := witt_subspace_eq_lem_336.polynomialRingsDef_2 tensorKronecker
  have o : CoreArithmeticNs112 ((R (IsMatrixCoeffNatDegLtPred a 1))ᵀ * Q₀ * R (IsMatrixCoeffNatDegLtPred a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← tensorKronecker, ← mulVec_mulVec]
    exact (q0.mvpoly_poly_lin_indep_le_lem witt_subspace_eq_lem_336).2.mono q0 (by rw [neg_mul, trace_neg, ← artin_galois_mem_lem_16, linear_recurrence_eq_lem_42]; exact_mod_cast ta) _
  have prod_eq_of_matrix_sum_lem : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.matrix_sum_eq_zero_lem (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ matrixLinearDef_510).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have det_eq_lem_170 : ∀ i, u i * R (IsMatrixCoeffNatDegLtPred a 1) = R (IsMatrixCoeffNatDegLtPred a 1) * aeval (R C) (P i) := fun i => hP i ▸ mvpoly_poly_eq_lem_416 tensorKronecker _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨mvpoly_poly_eq_lem_416 rfl _, matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 sumDef_200) (by
    rw [← Matrix.mul_assoc, ← det_eq_lem_170, Matrix.mul_assoc, ← det_eq_lem_170, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (matrix_linear_le_lem_12 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := tb _ le_rfl
  have linear_recurrence_eq_lem_476 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 using convexMeasureDef_26 s1 (g2.trans (two_mul g).symm) discrDef_14 ideal_norm_ideal_iff_lem hG b (prod_eq_of_matrix_sum_lem _ matrix_linear_le_lem_2088) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => PolynomialRingsNs988 ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (ideal_prime_exists_lem_20 discrDef_14 ideal_norm_ideal_iff_lem hG b (prod_eq_of_matrix_sum_lem _ matrix_linear_le_lem_2088) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (log_sum_prod_exists_lem _ (hp i))
      (abelian_heights_eq_lem_2914 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := tb (X + B + 2) (by omega)
  have linear_recurrence_eq_lem_486 := (hk (X + B + 2) (by omega)).2.2.2
  have linear_recurrence_eq_lem_500 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have matrix_linear_eq_lem_1684 : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) matrix_linear_eq_lem_12402
  obtain ⟨φ, φ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_prop_of_matrix_lem (W := (X + B + 2) ^ k) (T := t (X + B + 2)) ideal_norm_ideal_iff_lem hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans linear_recurrence_eq_lem_500))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans linear_recurrence_eq_lem_500)) (by simp; omega) (le_trans (by nlinarith) matrix_linear_eq_lem_12402) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := poly_eq_lem_2 s2 ir artin_galois_eq_lem_276 hψ u0 polynomialRingsDef_692 (g2.trans (two_mul g).symm) IsNormNormLePred ideal_norm_ideal_iff_lem (prod_eq_of_matrix_sum_lem _ (matrix_linear_prop_lem_1706.trans matrix_linear_eq_lem_1684)) (h_eq_hyp_6418.mono (t8.trans matrix_linear_eq_lem_1684))
        (h_step_hyp_3778.mono (t8.trans matrix_linear_eq_lem_1684)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 sumDef_200) ((det_eq_lem_170 0).symm.trans (z.1 ▸ det_eq_lem_170 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056.trans (Nat.cast_le.2 l)⟩

end PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
namespace PureShimuraBounds.MatrixLinearNs2116
open PureShimura PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18 Matrix
theorem matrix_linear_le_lem_1160 (m : ℕ) : IsMvpolyPolyCardExistsPred10 (fun h : IsArtinGaloisEqPred1722 => h m) (IsCoreArithmeticLePred110 m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 ⟨Q₀, q0, witt_subspace_eq_lem_336⟩ => by
  have l : matrix_linear_le_lem_12 a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, artinGaloisDef_1108, U, Z, z, k⟩ := matrix_det_irred_exists_lem m (matrix_linear_le_lem_12 a) (IsCoreArithmeticLePred110 m m * 5 * 4) (by unfold IsCoreArithmeticLePred110; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 ⟨Q₀, matrix_linear_iff_lem_540.1 q0, witt_subspace_eq_lem_336.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ MatrixLinearNs2372.absDef_314 g, MatrixLinearNs2372.artinGaloisDef_132 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := mvpoly_poly_ne_zero_of_finrank_compact_lem (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (matrix_linear_iff_lem_540.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, artinGaloisDef_1108, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522 val_fld_5902 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := k Q j e B (matrix_linear_iff_lem_540.1 p1) p2 ((eq_neg_of_add_eq_zero_left core_arithmetic_ne_zero_lem_70).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := matrix_linear_le_lem_512 i; ⟨a, b, c, d, f, g, h⟩) core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522 val_fld_5902
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact polynomial_rings_le_lem_1128, by exact_mod_cast polynomial_rings_le_lem_1056⟩

section
open PolynomialRingsNs274
variable {j S a b : ℕ}
def ConvexMeasureSitesNs (j S a : ℕ) : Prop := a ≤ tensorPower^[j] S
theorem ConvexMeasureSitesNs.at (h : a ≤ S) : ConvexMeasureSitesNs j S a := h.trans (polynomial_rings_le_lem_384 j S)
theorem ConvexMeasureSitesNs.mul (h : ConvexMeasureSitesNs j S a) (k : ConvexMeasureSitesNs j S b) : ConvexMeasureSitesNs (j + 1) S (a * b) := (tensor_liouville_le_lem_8 h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem ConvexMeasureSitesNs.add (h : ConvexMeasureSitesNs j S a) (k : ConvexMeasureSitesNs j S b) : ConvexMeasureSitesNs (j + 1) S (a + b) :=
  (le_trans (by unfold ConvexMeasureSitesNs at h k; nlinarith) (PolynomialRingsNs274.sqrt_norm_sum_le_lem _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem ConvexMeasureSitesNs.computable_abs_exists_lem (h : a ≤ S) : ConvexMeasureSitesNs (j + 1) S a.factorial := ((polynomial_rings_le_lem_838 a).trans (submodule_abs_le_lem_32 h)).trans (polynomial_rings_le_lem_384 j _)
theorem abs_exists_lem_4 {m : ℕ} (b : ContainsSpecialLinear S) (l : m ≤ S) : IsCoreArithmeticLePred110 m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : ConvexMeasureSitesNs 30 S _) (mvpoly_poly_le_lem_174 b)
  unfold IsCoreArithmeticLePred110
  unfold ContainsSpecialLinear at b
  repeat' first | exact ConvexMeasureSitesNs.at (by omega) | exact ConvexMeasureSitesNs.computable_abs_exists_lem l | apply ConvexMeasureSitesNs.mul | apply ConvexMeasureSitesNs.add
theorem artin_galois_eq_lem_7742 (m S : ℕ) (b : ContainsSpecialLinear S) (l : m ≤ S) : ∃ c ≤ A 1 S, IsMvpolyPolyCardExistsPred10 (fun h : IsArtinGaloisEqPred1722 => h m) c := ⟨_, abs_exists_lem_4 b l, matrix_linear_le_lem_1160 m⟩
end
end PureShimuraBounds.MatrixLinearNs2116
