module
public import Proofs.Derivation.DerivationMvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3379
open Matrix aux_sym_5167.V.aux_sym_6479
open Fintype (card)

def auxDef_10051 (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem ne_zero_of_option_lem_3 (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : auxDef_10051 n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [auxDef_10051, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [auxDef_10051, Option.elim]
    split_ifs <;> simp [this]

private def primeFinsetDef_22 (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem aux_iff_lem_2017 {n : ℕ} {q : Nat.Primes} : q ∈ primeFinsetDef_22 n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def finsetOptionDef_3 (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((primeFinsetDef_22 n).map Function.Embedding.some)

private theorem mem_of_option_lem_3 {n M : ℕ} {w : Option Nat.Primes} (h : auxDef_10051 n M w ≠ 1) :
    w ∈ finsetOptionDef_3 n := by
  rcases w with _ | q
  · simp [finsetOptionDef_3]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [auxDef_10051, hq])
    simp [finsetOptionDef_3, aux_iff_lem_2017, hq]

theorem aux_lem_15094 (n M : ℕ) : (Function.support fun w => auxDef_10051 n M w - 1).Finite := by
  refine (finsetOptionDef_3 n).finite_toSet.subset fun w hw => mem_of_option_lem_3 (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem eq_of_option_lem_5 (w : Option Nat.Primes) : aux_sym_5179 w 1 = 1 := by
  rcases w with _ | q <;> simp [aux_sym_5179]

private theorem of_prime_lem_103 (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem card_le_lem_404 (n : ℕ) : (primeFinsetDef_22 n).card ≤ n + 1 :=
  calc (primeFinsetDef_22 n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem log_le_lem_232 {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (aux_sym_5179 (some q) (auxDef_10051 n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have aux_sym_1386 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have aux_sym_1515 : Real.log (aux_sym_5179 (some q) (auxDef_10051 n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [aux_sym_5179, auxDef_10051, Option.elim, hq, ↓reduceIte, of_prime_lem_103]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have aux_sym_5406 : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) aux_sym_5406
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [aux_sym_1515]
  push_cast
  linarith

theorem log_sum_le_lem_26 (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (aux_sym_5179 w (auxDef_10051 n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have h_step_5770 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (aux_sym_5179 w (auxDef_10051 n M w))) ⊆ ↑(finsetOptionDef_3 n) := by
    intro w hw
    refine mem_of_option_lem_3 (M := M) fun h => hw ?_
    simp [h, eq_of_option_lem_5]
  rw [finsum_eq_sum_of_support_subset _ hsub, finsetOptionDef_3, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (aux_sym_5179 none (auxDef_10051 n M none)) = -(2 * Real.log M) := by
    simp only [aux_sym_5179, auxDef_10051, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((primeFinsetDef_22 n).card : ℝ) * (-T) ≤
      ∑ q ∈ primeFinsetDef_22 n, Real.log (aux_sym_5179 (Function.Embedding.some q) (auxDef_10051 n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => log_le_lem_232 hM (aux_iff_lem_2017.1 hq)
  have hcard : ((primeFinsetDef_22 n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_404 n) (by positivity)
  rw [hnone]
  nlinarith

private theorem eq_of_option_lem_23 (w : Option Nat.Primes) (s t : ℚ) : aux_sym_5179 w (s * t) = aux_sym_5179 w s * aux_sym_5179 w t := by
  rcases w with _ | q
  · simp [aux_sym_5179, abs_mul]
  · simp [aux_sym_5179, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem aux_eq_lem_10023 : aux_sym_5179 (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [aux_sym_5179, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem aux_le_lem_2582 {t : ℚ} (h : 0 ≤ padicValRat q t) : aux_sym_5179 (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [aux_sym_5179, ht]
  simp only [aux_sym_5179, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem aux_eq_lem_8926 {t : ℚ} (ht : t ≠ 0) : aux_sym_5179 (some q) t = aux_sym_5179 (some q) (q : ℕ) ^ padicValRat q t := by
  rw [aux_eq_lem_10023]
  simp only [aux_sym_5179, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem aux_le_lem_7441 {t : ℚ} (h : aux_sym_5179 (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have aux_sym_2439 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [aux_eq_lem_8926 q (mul_ne_zero aux_sym_2439 ht), aux_eq_lem_10023, padicValRat.mul aux_sym_2439 ht, padicValRat.self q.2.one_lt] at h
  have aux_sym_1386 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ aux_sym_1386).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem aux_le_lem_5214 {j : ℕ} (hj : j ≠ 0) : 1 ≤ aux_sym_5179 (some q) j * (j : ℝ) := by
  have aux_sym_2439 : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [aux_sym_5179, Option.elim]
  exact_mod_cast key

end Prime

theorem exists_of_derivation_option_lem (hP : aux_sym_66.AuxNs1230) (hB : AuxNs4600) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.aux_sym_57 n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : AuxNs3116 w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.aux_sym_6674 u f)) :
    ∃ y' : κ → ℚ, AuxNs3116 w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.aux_sym_6674 v ξ + (auxDef_10051 n M w • y) ᵥ* 𝒢.aux_sym_6674 u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, h_step_1557⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (aux_sym_66.aux_sym_195 none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ aux_sym_5179 none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [aux_sym_5179, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (h_step_1557 none 1 _).2 fun l => ?_⟩
      have hs : auxDef_10051 n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [auxDef_10051]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, eq_of_option_lem_23]
      have aux_sym_1515 : aux_sym_5179 none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [aux_sym_5179]
      rw [aux_sym_1515, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have aux_sym_2439 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases aux_sym_5980 : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (aux_sym_66.aux_sym_195 (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, aux_sym_5179 (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.aux_sym_6674 u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, eq_of_option_lem_23, aux_eq_lem_10023, inv_mul_le_iff₀ aux_sym_2439,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using aux_le_lem_5214 q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (h_step_1557 (some q) 1 _).2 fun l => ?_⟩
      have hs : auxDef_10051 n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [auxDef_10051, aux_sym_5980, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, eq_of_option_lem_23]
      have aux_sym_1515 : aux_sym_5179 (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [aux_sym_5179, of_prime_lem_103]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [aux_sym_1515, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : auxDef_10051 n M (some q) = 1 := by simp [auxDef_10051, aux_sym_5980]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (aux_sym_66.aux_sym_195 (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : aux_sym_5179 (some q) (q : ℕ) < 1 := by
      rw [aux_eq_lem_10023]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (aux_le_lem_2582 q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), aux_eq_lem_8926 q (hf l), aux_le_lem_2582 q (hc l)⟩
    exact ⟨C', c, hc0, fun l => aux_le_lem_7441 q ((hC' l).2 _ (aux_eq_lem_8926 q (hξ l)))⟩

end aux_sym_5167.V.AuxNs1303.AuxNs3379
