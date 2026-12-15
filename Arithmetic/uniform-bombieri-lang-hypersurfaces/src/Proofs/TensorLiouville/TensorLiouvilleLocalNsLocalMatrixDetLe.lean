module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs922LogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.TensorLiouvilleLocalNs
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs922

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem matrix_det_le_lem_16 {a b : ℚ} (ha : a ≤ 1) (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb polynomial_rings_eq_lem_496 zero_le_one).trans_eq (one_mul 1)


theorem det_eq_of_matrix_lem_240 (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem sum_le_of_matrix_det_lem_6 (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < combinatorics_graph_le_lem_16 w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have coeff_ne_zero_of_val_lem : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [combinatorics_graph_le_lem_16] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = combinatorics_graph_le_lem_16 w A := hg
  have diff_det_eq_of_matrix_lem_6 : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, diff_det_eq_of_matrix_lem_6, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [det_eq_of_matrix_lem_240, map_div₀, div_le_one (w.pos diff_det_eq_of_matrix_lem_6), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem det_abs_le_of_matrix_lem_4 {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def IsPrimePropPred26 (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, padicNormAbsPrimeDef w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def IsMatrixPrimePropPred6 (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, padicNormAbsPrimeDef w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem tensor_liouville_exists_of_prime_abs_lem (card_le_lem_860 : WittSubspaceNs188) (short : PadicNormMatrixDetStruct) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (h_step_hyp_37832 : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < combinatorics_graph_le_lem_16 (norm_iff_lem w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, IsPrimePropPred26 R ρ D M θ) ∨ ∃ e P, IsMatrixPrimePropPred6 R ρ D M e P := by
  classical
  choose g hg hc using fun w => sum_le_of_matrix_det_lem_6 (norm_iff_lem w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases h_step_hyp_37832 w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have h_abs_le_hyp_118 : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (h_abs_le_hyp_118 _).symm⟩)
  have matrix_linear_eq_lem_8968 : ∀ w (z : ℚ), norm_iff_lem w z = padicNormAbsPrimeDef w z := card_le_lem_860.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), norm_iff_lem (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [matrix_linear_eq_lem_8968] at hz
    simp only [padicNormAbsPrimeDef, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, h_ne_zero_hyp_2022, h_step_hyp_56556, h_norm_le_hyp_48⟩ | ⟨e, he0, heq, matrix_linear_eq_lem_4016⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, h_ne_zero_hyp_2022, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [padicNormAbsPrimeDef] using h_norm_le_hyp_48 k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := h_step_hyp_56556 q k
        simp only [padicNormAbsPrimeDef, Option.elim]
        exact_mod_cast h1
    · apply witt_subspace_eq_of_padic_norm_prime_lem
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine matrix_det_le_lem_16 (h_step_hyp_56556 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (h_norm_le_hyp_48 k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set h_matrix_eq_hyp_28 : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with h_step_hyp_25226
    have mvpoly_poly_coeff_eq_lem_106 : ∀ h, (Int.castRingHom ℚ).mapMatrix (h_matrix_eq_hyp_28 h) = A h := fun h => by
      ext b a
      simp [hA, h_step_hyp_25226, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have h_det_hyp_18 : ∀ h, (((h_matrix_eq_hyp_28 h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← mvpoly_poly_coeff_eq_lem_106 h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(h_matrix_eq_hyp_28 h).adjugate b k, by rw [← mvpoly_poly_coeff_eq_lem_106 h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, h_abs_le_hyp_118]
    have hΔ : ∀ w, (h_matrix_eq_hyp_28 (g w)).det ≠ 0 := fun w h0 => by
      have e := h_det_hyp_18 (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have h_eq_hyp_322 : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (h_matrix_eq_hyp_28 h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((h_matrix_eq_hyp_28 h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have h_step_hyp_704 : ∀ w, P = ((h_matrix_eq_hyp_28 (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((h_matrix_eq_hyp_28 h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have h_step_hyp_44440 : (1 : ℝ) ≤ D * M := by nlinarith
    have h_log_hyp_526 : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have h_det_abs_le_hyp : ∀ h, |((h_matrix_eq_hyp_28 h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := det_abs_le_of_matrix_lem_4 (h_log_hyp_526 h)
      rw [← h_det_hyp_18] at this
      simpa using this
    have h_abs_le_hyp_34 : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine det_abs_le_of_matrix_lem_4 fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact h_log_hyp_526 h i j
    have val_fld_1424 : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ h_step_hyp_44440)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [padicNormAbsPrimeDef, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [matrix_linear_eq_lem_8968] at this
                simpa [padicNormAbsPrimeDef] using this
              · simpa using matrix_linear_eq_lem_4016 k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact matrix_det_le_lem_16 (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [padicNormAbsPrimeDef, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((h_matrix_eq_hyp_28 h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact h_det_abs_le_hyp h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ val_fld_1424 (Finset.card_le_univ _)
    · apply witt_subspace_eq_of_padic_norm_prime_lem
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((h_matrix_eq_hyp_28 (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (h_eq_hyp_322 (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← h_det_hyp_18] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine matrix_det_le_lem_16 (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact matrix_det_le_lem_16 (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((h_matrix_eq_hyp_28 (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((h_matrix_eq_hyp_28 (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((h_matrix_eq_hyp_28 (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((h_matrix_eq_hyp_28 h).det).natAbs : ℕ) : ℚ) *
          ((((h_matrix_eq_hyp_28 (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [h_step_hyp_704 (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact matrix_det_le_lem_16 (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((h_matrix_eq_hyp_28 (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((h_matrix_eq_hyp_28 (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (h_eq_hyp_322 (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← h_det_hyp_18, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((h_matrix_eq_hyp_28 (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (h_abs_le_hyp_34 _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using matrix_linear_eq_lem_4016 k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.TensorLiouvilleLocalNs

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.TensorLiouvilleLocalNs
  Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs922 Matrix

theorem witt_subspace_eq_lem_192 : WittSubspaceNs1152 := by
  intro values matrixDef_584 card_le_lem_860 limit short 𝒮 X Φ r v μ hΦ core_arithmetic_eq_lem_15176 ε hε
  classical
  obtain ⟨polynomialRingsDef_1212, -, -, -, -, sum_le_lem_616, -, matrix_det_prod_le_lem_8⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => matrixLinearDef_634 X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set submoduleAbsDef_18 : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w with h_step_hyp_38272
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set CoreArithmeticNs3878 : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with h_exists_hyp_264
  set CombinatoricsGraphNs978 : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with h_step_hyp_480
  have prop_fld_1538 : ∀ i, 0 ≤ CombinatoricsGraphNs978 i := fun i => by simp only [h_step_hyp_480]; positivity
  have h_lt_hyp_894 : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < CoreArithmeticNs3878 i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have h_eq_hyp_7622 : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have coreArithmeticDef_2268 : ArtinGaloisNs2378 𝒮 fun i => (CoreArithmeticNs3878 i : ℝ) := by
    simp only [h_exists_hyp_264, Nat.cast_prod]
    exact prod_mem_lem_176 _ fun p _ => (abs_eq_lem_142 (h_eq_hyp_7622 p)).1
  have core_arithmetic_eq_lem_10966 : ArtinGaloisNs2378 𝒮 CombinatoricsGraphNs978 := (exp_abs_le_lem 1).add (sum_mem_lem_1078 _ fun p _ => (abs_eq_lem_142 (h_eq_hyp_7622 p)).2)
  have h_step_hyp_10578 : ArtinGaloisNs2378 𝒮 ρ := exp_eq_lem_110 (-μ)
  have h_step_hyp_25362 : ArtinGaloisNs2378 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (exp_abs_le_lem _).mul (exp_eq_lem_110 μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < combinatorics_graph_le_lem_16 (norm_iff_lem w) (submoduleAbsDef_18 i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, IsPrimePropPred26 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) θ) ∨
      ∃ e P, IsMatrixPrimePropPred6 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) e P := by
    refine hvol.mono fun i hi => tensor_liouville_exists_of_prime_abs_lem card_le_lem_860 short (xs i) (submoduleAbsDef_18 i) (fun w f => ?_) hi (h_lt_hyp_894 i) (hD0 i)
      (fun f a => witt_subspace_eq_lem_2518 (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.MatrixLinearNs2364 i w f
    · left
      funext a
      simp [h_step_hyp_38272, polynomial_rings_eq_lem_4394, h, hxs, hy]
    · right
      funext a
      simp [h_step_hyp_38272, polynomial_rings_eq_lem_4394, h]
  have h_step_hyp_5298 : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      abelianHeightsDef_608 v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => matrix_det_prod_le_lem_8 (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (polynomialRingsDef_1212 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (abelianHeightsDef_608 v fun k => (g k : X.K)) := by
      rw [abelianHeightsDef_608, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have matrix_linear_eq_lem_9940 : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [matrix_linear_eq_lem_9940, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, IsPrimePropPred26 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, IsPrimePropPred26 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, IsPrimePropPred26 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      witt_subspace_eventually_of_abs_lem (P := CoreArithmeticNs3878) (B := fun i => r * ρ i * CombinatoricsGraphNs978 i)
        (coreArithmeticDef_2268.mul ((exp_abs_le_lem 1).add (((exp_abs_le_lem r).mul h_step_hyp_10578).mul core_arithmetic_eq_lem_10966)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, h_step_hyp_30930, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (polynomialRingsDef_1212 0))).exists
      apply hi.1
      funext a
      rw [← h_step_hyp_30930 a, h0]
      simpa using hzi
    · filter_upwards [hspec, h_step_hyp_5298, Filter.eventually_all.2 hΘ] with i hi hj h_step_hyp_30930
      intro w
      obtain ⟨g, c, diff_det_eq_of_matrix_lem_6, hcb, hsum⟩ := hi.2.1 w
      have core_arithmetic_eq_lem_7230 : ∀ k, X.MatrixLinearNs2364 i w (g k) := fun k => by
        by_contra hk
        exact diff_det_eq_of_matrix_lem_6 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [h_step_hyp_38272, polynomial_rings_eq_lem_4394, hk])
      have artin_galois_le_lem_3434 : ∀ k a, submoduleAbsDef_18 i w (g k) a = xs i (g k) a := fun k a => by simp [h_step_hyp_38272, polynomial_rings_eq_lem_4394, core_arithmetic_eq_lem_7230 k, hxs, hy]
      have h_eq_hyp_8270 : (Matrix.of fun b a => submoduleAbsDef_18 i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact artin_galois_le_lem_3434 b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, core_arithmetic_eq_lem_7230 k, hcb k⟩, hj g (h_eq_hyp_8270 ▸ diff_det_eq_of_matrix_lem_6), fun a => ?_⟩
      rw [h_step_hyp_30930 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [artin_galois_le_lem_3434]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, IsMatrixPrimePropPred6 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set sum_eq_lem_1098 : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, IsMatrixPrimePropPred6 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) e P then h.choose else 0 with core_arithmetic_eq_lem_4516
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, IsMatrixPrimePropPred6 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, IsMatrixPrimePropPred6 (submoduleAbsDef_18 i) (ρ i) (CoreArithmeticNs3878 i) (CombinatoricsGraphNs978 i) (sum_eq_lem_1098 i) (Ps i) :=
      hB.mono fun i hi => by simp only [core_arithmetic_eq_lem_4516, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have artinGaloisDef_74 : ArtinGaloisNs2378 𝒮 fun i => (r.factorial : ℝ) * (CoreArithmeticNs3878 i * CombinatoricsGraphNs978 i) ^ r := (exp_abs_le_lem _).mul ((coreArithmeticDef_2268.mul core_arithmetic_eq_lem_10966).pow r)
    have h_step_hyp_52922 : ArtinGaloisNs2378 𝒮 fun i => ((r.factorial : ℝ) * (CoreArithmeticNs3878 i * CombinatoricsGraphNs978 i) ^ r) ^ Fintype.card (Fin r → Φ) := artinGaloisDef_74.pow _
    have h_step_hyp_44370 : ArtinGaloisNs2378 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (CoreArithmeticNs3878 i * CombinatoricsGraphNs978 i) ^ r) * (CoreArithmeticNs3878 i * (3 ^ r / ρ i)) :=
      ((exp_abs_le_lem _).mul artinGaloisDef_74).mul (coreArithmeticDef_2268.mul h_step_hyp_25362)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (sum_eq_lem_1098 i b a) ≤ C * 𝒮.J i := fun b a =>
      witt_subspace_eventually_of_abs_lem (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (CoreArithmeticNs3878 i * CombinatoricsGraphNs978 i) ^ r) * (CoreArithmeticNs3878 i * (3 ^ r / ρ i)))
        ((h_step_hyp_52922.mul ((exp_abs_le_lem 1).add h_step_hyp_44370)).mono (hspec.mono fun i hi => by
          have h0 := prop_fld_1538 i
          have h1 := h_lt_hyp_894 i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (CoreArithmeticNs3878 i * CombinatoricsGraphNs978 i) ^ r) * (CoreArithmeticNs3878 i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => sum_eq_lem_1098 i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with h_mem_hyp_3708
    have h_lt_hyp_2190 : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = sum_eq_lem_1098 i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, h_step_hyp_27596, hd, hz⟩ := (hspec.and (h_lt_hyp_2190.and ((matrix_det_prod_le_lem_8 (Fin r) eL).and (polynomialRingsDef_1212 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (sum_eq_lem_1098 i)ᵀ := by
        ext a b
        simp [h_mem_hyp_3708, h_step_hyp_27596]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have h_eq_hyp_6070 : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have matrixLinearDef_1242 : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.primeDef_174 v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (sum_le_lem_616 (Fin r) Finset.univ fun b => eL a b * X.primeDef_174 v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.primeDef_174 v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, h_lt_hyp_2190, h_eq_hyp_6070, matrixLinearDef_1242] with i hi h_step_hyp_27596 h_step_hyp_33912 h_step_hyp_622
      intro w f hf matrix_linear_ne_zero_lem_686
      rw [h_step_hyp_622 ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, submoduleAbsDef_18 i w ⟨f, hf⟩ b * sum_eq_lem_1098 i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h_step_hyp_27596, mul_comm]
        congr 1
        simp [h_step_hyp_38272, polynomial_rings_eq_lem_4394, matrix_linear_ne_zero_lem_686, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right h_step_hyp_33912 (Real.exp_pos _).le
      · exact le_rfl

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
