module
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.AbelianHeightsNs288
open Matrix Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

def IsPrimePrimeNeZeroPred (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem abs_ne_zero_of_prime_lem (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : IsPrimePrimeNeZeroPred n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [IsPrimePrimeNeZeroPred, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [IsPrimePrimeNeZeroPred, Option.elim]
    split_ifs <;> simp [this]

private def IsPrimeIffPred26 (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem prime_iff_lem_54 {n : ℕ} {q : Nat.Primes} : q ∈ IsPrimeIffPred26 n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def primeDef_22 (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((IsPrimeIffPred26 n).map Function.Embedding.some)

private theorem witt_subspace_mem_of_prime_lem_18 {n M : ℕ} {w : Option Nat.Primes} (h : IsPrimePrimeNeZeroPred n M w ≠ 1) :
    w ∈ primeDef_22 n := by
  rcases w with _ | q
  · simp [primeDef_22]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [IsPrimePrimeNeZeroPred, hq])
    simp [primeDef_22, prime_iff_lem_54, hq]

theorem supp_eq_lem_38 (n M : ℕ) : (Function.support fun w => IsPrimePrimeNeZeroPred n M w - 1).Finite := by
  refine (primeDef_22 n).finite_toSet.subset fun w hw => witt_subspace_mem_of_prime_lem_18 (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem padic_norm_prime_abs_lt_lem (w : Option Nat.Primes) : padicNormAbsPrimeDef w 1 = 1 := by
  rcases w with _ | q <;> simp [padicNormAbsPrimeDef]

private theorem padic_norm_card_le_of_prime_lem (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem prime_card_le_lem_18 (n : ℕ) : (IsPrimeIffPred26 n).card ≤ n + 1 :=
  calc (IsPrimeIffPred26 n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem log_le_of_prime_lem_10 {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (padicNormAbsPrimeDef (some q) (IsPrimePrimeNeZeroPred n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have zmodDef_48 : Real.log (padicNormAbsPrimeDef (some q) (IsPrimePrimeNeZeroPred n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [padicNormAbsPrimeDef, IsPrimePrimeNeZeroPred, Option.elim, hq, ↓reduceIte, padic_norm_card_le_of_prime_lem]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have deriv_coeff_nat_deg_le_lem_6 : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) deriv_coeff_nat_deg_le_lem_6
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [zmodDef_48]
  push_cast
  linarith

theorem log_sum_le_lem_68 (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (padicNormAbsPrimeDef w (IsPrimePrimeNeZeroPred n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have h_log_le_hyp_124 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (padicNormAbsPrimeDef w (IsPrimePrimeNeZeroPred n M w))) ⊆ ↑(primeDef_22 n) := by
    intro w hw
    refine witt_subspace_mem_of_prime_lem_18 (M := M) fun h => hw ?_
    simp [h, padic_norm_prime_abs_lt_lem]
  rw [finsum_eq_sum_of_support_subset _ hsub, primeDef_22, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (padicNormAbsPrimeDef none (IsPrimePrimeNeZeroPred n M none)) = -(2 * Real.log M) := by
    simp only [padicNormAbsPrimeDef, IsPrimePrimeNeZeroPred, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((IsPrimeIffPred26 n).card : ℝ) * (-T) ≤
      ∑ q ∈ IsPrimeIffPred26 n, Real.log (padicNormAbsPrimeDef (Function.Embedding.some q) (IsPrimePrimeNeZeroPred n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => log_le_of_prime_lem_10 hM (prime_iff_lem_54.1 hq)
  have hcard : ((IsPrimeIffPred26 n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast prime_card_le_lem_18 n) (by positivity)
  rw [hnone]
  nlinarith

private theorem padic_norm_prime_abs_eq_lem (w : Option Nat.Primes) (s t : ℚ) : padicNormAbsPrimeDef w (s * t) = padicNormAbsPrimeDef w s * padicNormAbsPrimeDef w t := by
  rcases w with _ | q
  · simp [padicNormAbsPrimeDef, abs_mul]
  · simp [padicNormAbsPrimeDef, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem padic_norm_padic_val_prime_le_lem : padicNormAbsPrimeDef (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [padicNormAbsPrimeDef, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem padic_norm_eq_zero_of_padic_val_lem {t : ℚ} (h : 0 ≤ padicValRat q t) : padicNormAbsPrimeDef (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [padicNormAbsPrimeDef, ht]
  simp only [padicNormAbsPrimeDef, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem padic_norm_padic_val_le_lem_2 {t : ℚ} (ht : t ≠ 0) : padicNormAbsPrimeDef (some q) t = padicNormAbsPrimeDef (some q) (q : ℕ) ^ padicValRat q t := by
  rw [padic_norm_padic_val_prime_le_lem]
  simp only [padicNormAbsPrimeDef, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem padic_val_ne_zero_lem_6 {t : ℚ} (h : padicNormAbsPrimeDef (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have polynomial_rings_eq_lem_1442 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [padic_norm_padic_val_le_lem_2 q (mul_ne_zero polynomial_rings_eq_lem_1442 ht), padic_norm_padic_val_prime_le_lem, padicValRat.mul polynomial_rings_eq_lem_1442 ht, padicValRat.self q.2.one_lt] at h
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ polynomial_rings_eq_lem_774).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem witt_subspace_le_lem_652 {j : ℕ} (hj : j ≠ 0) : 1 ≤ padicNormAbsPrimeDef (some q) j * (j : ℝ) := by
  have polynomial_rings_eq_lem_1442 : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [padicNormAbsPrimeDef, Option.elim]
  exact_mod_cast key

end Prime

theorem witt_subspace_prop_of_prime_lem_42 (hP : MatrixLinearNs12.WittSubspaceNs188) (hB : WittSubspaceNormsNs4) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.ConvexMeasureNs16 n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : WittSubspaceNs514 w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u f)) :
    ∃ y' : κ → ℚ, WittSubspaceNs514 w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.polynomial_rings_eq_lem_4394 v ξ + (IsPrimePrimeNeZeroPred n M w • y) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, h_sum_le_hyp_4⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (MatrixLinearNs12.norm_iff_lem none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ padicNormAbsPrimeDef none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [padicNormAbsPrimeDef, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (h_sum_le_hyp_4 none 1 _).2 fun l => ?_⟩
      have hs : IsPrimePrimeNeZeroPred n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [IsPrimePrimeNeZeroPred]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, padic_norm_prime_abs_eq_lem]
      have zmodDef_48 : padicNormAbsPrimeDef none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [padicNormAbsPrimeDef]
      rw [zmodDef_48, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases matrix_linear_lt_lem_254 : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (MatrixLinearNs12.norm_iff_lem (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, padicNormAbsPrimeDef (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, padic_norm_prime_abs_eq_lem, padic_norm_padic_val_prime_le_lem, inv_mul_le_iff₀ polynomial_rings_eq_lem_1442,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using witt_subspace_le_lem_652 q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (h_sum_le_hyp_4 (some q) 1 _).2 fun l => ?_⟩
      have hs : IsPrimePrimeNeZeroPred n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [IsPrimePrimeNeZeroPred, matrix_linear_lt_lem_254, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, padic_norm_prime_abs_eq_lem]
      have zmodDef_48 : padicNormAbsPrimeDef (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [padicNormAbsPrimeDef, padic_norm_card_le_of_prime_lem]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [zmodDef_48, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : IsPrimePrimeNeZeroPred n M (some q) = 1 := by simp [IsPrimePrimeNeZeroPred, matrix_linear_lt_lem_254]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (MatrixLinearNs12.norm_iff_lem (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : padicNormAbsPrimeDef (some q) (q : ℕ) < 1 := by
      rw [padic_norm_padic_val_prime_le_lem]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (padic_norm_eq_zero_of_padic_val_lem q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), padic_norm_padic_val_le_lem_2 q (hf l), padic_norm_eq_zero_of_padic_val_lem q (hc l)⟩
    exact ⟨C', c, hc0, fun l => padic_val_ne_zero_lem_6 q ((hC' l).2 _ (padic_norm_padic_val_le_lem_2 q (hξ l)))⟩

end Arithmetic2.V.SharpForm.AbelianHeightsNs288
