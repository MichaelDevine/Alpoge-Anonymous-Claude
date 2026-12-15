module
public import Proofs.WittSubspace.CorollariesDetLogNorm

@[expose] public section

namespace Corollaries

private lemma matrix_linear_eq_lem_8122 (A B c : ℤ) (w : Fin 2 → ℤ) :
    wittSubspaceDef_58 A B (fun k => c * w k) = fun k => c ^ 4 * wittSubspaceDef_58 A B w k := by
  funext k
  fin_cases k <;> simp [wittSubspaceDef_58] <;> ring

private lemma mvpoly_poly_eq_lem_1358 (A B : ℤ) (w : Fin 2 → ℤ) (P : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (k : Fin 2) :
    MvPolynomial.eval w (wittSubspaceDef_58 A B P k) = wittSubspaceDef_58 A B (fun t => MvPolynomial.eval w (P t)) k := by
  fin_cases k <;> simp [wittSubspaceDef_58]

private lemma mvpoly_poly_eq_lem_2304 (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    MvPolynomial.eval w (mvpolyPolyMvpolyDef_292 A B i k) = (wittSubspaceDef_58 A B)^[i] w k := by
  induction i generalizing k with
  | zero => fin_cases k <;> simp [mvpolyPolyMvpolyDef_292]
  | succ i ih =>
    rw [mvpolyPolyMvpolyDef_292, mvpoly_poly_eq_lem_1358, Function.iterate_succ_apply']
    congr 1
    funext t
    exact ih t

private lemma padic_val_ne_zero_of_prime_lem_2 (hC : IsCoprimeNeZeroPred2) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    {p : ℕ} [Fact p.Prime] (W : Fin 2 → ℤ) (hW : Int.gcd (W 0) (W 1) ≠ 0) :
    Int.gcd (wittSubspaceDef_58 A B W 0) (wittSubspaceDef_58 A B W 1) ≠ 0 ∧
      padicValNat p (Int.gcd (wittSubspaceDef_58 A B W 0) (wittSubspaceDef_58 A B W 1)) ≤
        4 * padicValNat p (Int.gcd (W 0) (W 1)) + padicValInt p (4 * wittSubspaceDef_222 A B) := by
  set g := Int.gcd (W 0) (W 1) with hg
  have h_lt_hyp_1018 : 0 < g := Nat.pos_of_ne_zero hW
  set a := W 0 / (g : ℤ) with ha
  set b := W 1 / (g : ℤ) with hb
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd h_lt_hyp_1018)
  have h_step_hyp_38784 : W = fun k => (g : ℤ) * (![a, b] : Fin 2 → ℤ) k := by
    funext k
    fin_cases k
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left (W 0) (W 1))).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right (W 0) (W 1))).symm
  have hc := hC A B hD a b hab
  set c := Int.gcd (wittSubspaceDef_58 A B ![a, b] 0) (wittSubspaceDef_58 A B ![a, b] 1) with h_step_hyp_53444
  have h_le_hyp_3528 : (4 * wittSubspaceDef_222 A B) ≠ 0 := mul_ne_zero (by norm_num) hD
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hc
    exact h_le_hyp_3528 hc
  have key : Int.gcd (wittSubspaceDef_58 A B W 0) (wittSubspaceDef_58 A B W 1) = g ^ 4 * c := by
    rw [h_step_hyp_38784, matrix_linear_eq_lem_8122]
    simp only
    rw [Int.gcd_mul_left]
    simp [c, Int.natAbs_pow]
  have h_le_hyp_7930 : g ^ 4 ≠ 0 := pow_ne_zero _ hW
  refine ⟨key ▸ mul_ne_zero h_le_hyp_7930 hc0, ?_⟩
  rw [key, padicValNat.mul h_le_hyp_7930 hc0, padicValNat.pow g 4]
  have hcle : padicValNat p c ≤ padicValInt p (4 * wittSubspaceDef_222 A B) := by
    have hdvd : c ∣ (4 * wittSubspaceDef_222 A B).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hc
      simpa using this
    have coeff_ne_zero_of_val_lem : (4 * wittSubspaceDef_222 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h_le_hyp_3528
    rw [padicValInt]
    exact (padicValNat_dvd_iff_le coeff_ne_zero_of_val_lem).mp ((pow_padicValNat_dvd (n := c)).trans hdvd)
  omega

private def padicValCoprimeDef (A B : ℤ) (p : ℕ) (w : Fin 2 → ℤ) (i : ℕ) : ℕ :=
  padicValNat p (Int.gcd ((wittSubspaceDef_58 A B)^[i] w 0) ((wittSubspaceDef_58 A B)^[i] w 1))

private lemma witt_subspace_ne_zero_of_coprime_lem (hC : IsCoprimeNeZeroPred2) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) (i : ℕ) :
    Int.gcd ((wittSubspaceDef_58 A B)^[i] w 0) ((wittSubspaceDef_58 A B)^[i] w 1) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction i with
  | zero => simp [Int.isCoprime_iff_gcd_eq_one.mp hw]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (padic_val_ne_zero_of_prime_lem_2 (p := 2) hC hD _ ih).1

private lemma padic_val_le_of_prime_coprime_lem (hC : IsCoprimeNeZeroPred2) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) {p : ℕ}
    [Fact p.Prime] (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) (i k : ℕ) :
    3 * padicValCoprimeDef A B p w (i + k) + padicValInt p (4 * wittSubspaceDef_222 A B) ≤
      4 ^ k * (3 * padicValCoprimeDef A B p w i + padicValInt p (4 * wittSubspaceDef_222 A B)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (padic_val_ne_zero_of_prime_lem_2 (p := p) hC hD _
      (witt_subspace_ne_zero_of_coprime_lem hC hD w hw (i + k))).2
    have hs : padicValCoprimeDef A B p w (i + (k + 1)) ≤
        4 * padicValCoprimeDef A B p w (i + k) + padicValInt p (4 * wittSubspaceDef_222 A B) := by
      rw [padicValCoprimeDef, ← add_assoc, Function.iterate_succ_apply']
      exact h
    rw [pow_succ]
    nlinarith

private lemma padic_val_sum_le_of_prime_coprime_lem (hC : IsCoprimeNeZeroPred2) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) {p : ℕ}
    [Fact p.Prime] (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) {j m : ℕ} (hjm : j ≤ m) :
    ((4 : ℝ) ^ j - 1) / 4 ^ m * (padicValCoprimeDef A B p w m : ℝ) -
        3 * j * (padicValInt p (4 * wittSubspaceDef_222 A B) : ℝ) ≤
      ((∑ i : Fin j, 3 * padicValCoprimeDef A B p w i : ℕ) : ℝ) := by
  set d : ℝ := (padicValInt p (4 * wittSubspaceDef_222 A B) : ℝ) with hd
  set em : ℝ := (padicValCoprimeDef A B p w m : ℝ) with hem
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have hi : ∀ i : Fin j, 3 * (4 : ℝ) ^ (i : ℕ) * (em / 4 ^ m) - d ≤
      3 * (padicValCoprimeDef A B p w i : ℝ) := by
    intro i
    have hle : (i : ℕ) ≤ m := by omega
    have h := padic_val_le_of_prime_coprime_lem (p := p) hC hD w hw i (m - i)
    rw [Nat.add_sub_cancel' hle] at h
    have hr : 3 * em + d ≤ (4 : ℝ) ^ (m - i) * (3 * (padicValCoprimeDef A B p w i : ℝ) + d) := by
      rw [hd, hem]
      exact_mod_cast h
    have h4 : (4 : ℝ) ^ m = 4 ^ (i : ℕ) * 4 ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hpos : (0 : ℝ) < 4 ^ (i : ℕ) := by positivity
    have h_lt_hyp_1972 : (0 : ℝ) < 4 ^ (m - i) := by positivity
    rw [mul_div_assoc', sub_le_iff_le_add, div_le_iff₀ (by positivity), h4]
    nlinarith [mul_le_mul_of_nonneg_left hr hpos.le, mul_nonneg hpos.le core_arithmetic_exists_lem_828,
      mul_nonneg (mul_nonneg hpos.le h_lt_hyp_1972.le) core_arithmetic_exists_lem_828]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have h_eq_hyp_9550 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 3 * (4 : ℝ) ^ i = 4 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => 3 * (4 : ℝ) ^ i) j, h_eq_hyp_9550] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast
  have hj : (0 : ℝ) ≤ j * d := mul_nonneg (Nat.cast_nonneg _) core_arithmetic_exists_lem_828
  calc ((4 : ℝ) ^ j - 1) / 4 ^ m * em - 3 * j * d
      ≤ (4 ^ j - 1) * (em / 4 ^ m) - j * d := by rw [div_mul_eq_mul_div, mul_div_assoc]; linarith
    _ ≤ _ := hsum

private lemma sum_dvd_lem_26 (A B : ℤ) (p j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ)
    (a b : Fin j → Fin 4) :
    (p : ℤ) ^ (∑ i : Fin j, 3 * padicValCoprimeDef A B p (v b) i) ∣ matrixDef_144 A B j v a b := by
  simp only [matrixDef_144, mvpolyPolyProdDef_4, Matrix.of_apply, map_prod, map_mul, map_pow,
    mvpoly_poly_eq_lem_2304]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  have hdvd : ∀ k : Fin 2, (p : ℤ) ^ padicValCoprimeDef A B p (v b) i ∣ (wittSubspaceDef_58 A B)^[i] (v b) k := by
    intro k
    have h1 : ((p ^ padicValCoprimeDef A B p (v b) i : ℕ) : ℤ) ∣
        (Int.gcd ((wittSubspaceDef_58 A B)^[i] (v b) 0) ((wittSubspaceDef_58 A B)^[i] (v b) 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    push_cast at h1
    fin_cases k
    · exact h1.trans (Int.gcd_dvd_left _ _)
    · exact h1.trans (Int.gcd_dvd_right _ _)
  have ha : (a i : ℕ) + (3 - (a i : ℕ)) = 3 := by omega
  calc (p : ℤ) ^ (3 * padicValCoprimeDef A B p (v b) i)
      = ((p : ℤ) ^ padicValCoprimeDef A B p (v b) i) ^ (a i : ℕ) *
          ((p : ℤ) ^ padicValCoprimeDef A B p (v b) i) ^ (3 - (a i : ℕ)) := by
        rw [← pow_add, ha, ← pow_mul, mul_comm]
    _ ∣ _ := mul_dvd_mul (pow_dvd_pow_of_dvd (hdvd 0) _) (pow_dvd_pow_of_dvd (hdvd 1) _)

private lemma det_sum_dvd_lem (A B : ℤ) (p j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    (p : ℤ) ^ (∑ b, ∑ i : Fin j, 3 * padicValCoprimeDef A B p (v b) i) ∣
      (matrixDef_144 A B j v).det := by
  set M := matrixDef_144 A B j v
  set c : (Fin j → Fin 4) → ℤ := fun b =>
    (p : ℤ) ^ (∑ i : Fin j, 3 * padicValCoprimeDef A B p (v b) i)
  have hM : M = (Matrix.of fun a b => M a b / c b) * Matrix.diagonal c := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.of_apply]
    exact (Int.ediv_mul_cancel (sum_dvd_lem_26 A B p j v a b)).symm
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact Dvd.intro_left _ rfl

theorem prime_eq_lem_180 : IsWittSubspaceEqPred1392 := by
  intro hC A B hD p hp j m v hjm core_arithmetic_eq_lem_15176 diff_det_eq_of_matrix_lem_6
  have : Fact p.Prime := ⟨hp⟩
  have zmodDef_48 : ∑ b, ∑ i : Fin j, 3 * padicValCoprimeDef A B p (v b) i ≤
      padicValInt p (matrixDef_144 A B j v).det :=
    ((padicValInt_dvd_iff _ _).mp (det_sum_dvd_lem A B p j v)).resolve_left diff_det_eq_of_matrix_lem_6
  calc _ ≤ ∑ b, ((∑ i : Fin j, 3 * padicValCoprimeDef A B p (v b) i : ℕ) : ℝ) :=
        Finset.sum_le_sum fun b _ => padic_val_sum_le_of_prime_coprime_lem hC hD (v b) (core_arithmetic_eq_lem_15176 b) hjm
    _ = ((∑ b, ∑ i : Fin j, 3 * padicValCoprimeDef A B p (v b) i : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast zmodDef_48

end Corollaries
