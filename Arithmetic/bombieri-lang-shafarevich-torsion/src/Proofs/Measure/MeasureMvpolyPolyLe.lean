import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_le_lem_10 (ξ : AuxStruct22 n) (j : Fin n) : ‖ξ j‖ ≤ 1 + aux_sym_1914 ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ aux_sym_1914 ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma norm_eval_le_lem (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + aux_sym_1914 ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + aux_sym_1914 ξ := le_add_of_nonneg_right (aux_sym_6697 ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + aux_sym_1914 ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_10 ξ i) _
    _ = (1 + aux_sym_1914 ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + aux_sym_1914 ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma eq_of_mvpoly_poly_lem_20 (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : AuxStruct22 n × ℂ) :
    aux_sym_636 (c • S) p = c * aux_sym_636 S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, aux_sym_636, aux_sym_636, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma sum_eq_of_mvpoly_poly_lem_5 {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : AuxStruct22 n × ℂ) : aux_sym_636 (∑ i, c i • S i) p = ∑ i, c i * aux_sym_636 (S i) p := by
  rw [aux_sym_636, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => eq_of_mvpoly_poly_lem_20 (c i) (S i) p

private lemma le_of_mvpoly_poly_lem (Z : aux_sym_280 n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.aux_sym_8326 ^ e))
    {p : AuxStruct22 n × ℂ} (hp : p ∈ Z.aux_sym_8060) : 1 ≤ aux_sym_1914 (Z.aux_sym_177 X e p) := by
  have h0 : Z.aux_sym_177 X e p 0 = 1 := by
    rw [aux_sym_280.aux_sym_177, hX, aux_sym_636, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.aux_sym_177 X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [aux_sym_1914, h0] using this

theorem aux_lem_33362 : auxDef_2770 := by
  intro h_step_19438 h_step_39162 h_step_43202 n N e b Z X w a A hn ha h_step_54353 hw h_step_28213 C
  obtain ⟨a₀, ha₀⟩ := h_step_19438 n Z w hn hw
  obtain ⟨τ, hτ, aux_sym_398⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := h_step_43202 n Z
  obtain ⟨E, E', hE⟩ := h_step_39162 n N e a₀ Z X h_step_54353
  obtain ⟨c, -, hc⟩ := norm_eval_le_lem (Z.aux_sym_8326 ^ e₀)
  set D := (Z.aux_sym_8326 ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [aux_sym_398] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.aux_sym_8060, aux_sym_636 S p =
        MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e₀ * (MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060, ‖aux_sym_636 S p‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m) ≤
        B * (1 + aux_sym_1914 p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨h_step_52819, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + aux_sym_1914 p.1)) (b * m) j
      (m * A) h_step_52819 hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + aux_sym_1914 p.1) := Real.log_nonneg (by linarith [aux_sym_6697 p.1])
        have h1 := mul_le_mul_of_nonneg_left (h_step_28213 p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.complexDerivDef_10 fun p => MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.aux_sym_8326).differentiableOn.mono (subset_univ U)).pow
        E).mul (h_step_52819 U t ht)
    obtain ⟨S, h_step_51373, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m) := one_le_pow₀ (le_of_mvpoly_poly_lem Z h_step_54353 hp)
      have hP : 1 ≤ (1 + aux_sym_1914 p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (aux_sym_6697 p.1))
      have h_step_44554 := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + aux_sym_1914 p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + aux_sym_1914 p.1) ^ (j + E') := h_step_44554
          _ ≤ max B 0 * (1 + aux_sym_1914 p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, h_step_51373, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have h_step_44554 := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m) := pow_nonneg (aux_sym_6697 _) _
    have hQ : 0 ≤ (1 + aux_sym_1914 p.1) := by linarith [aux_sym_6697 p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E * h i p‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m))
        ≤ (c * (1 + aux_sym_1914 p.1) ^ D) ^ 2 * (max B 0 * (1 + aux_sym_1914 p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (h_step_44554.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + aux_sym_1914 p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S h_step_51373 h_step_12482 h_step_17351 using key
  refine ⟨k, S, hk, ?_, fun i => ⟨h_step_51373 i, h_step_17351 i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have aux_sym_6647 : ∀ p ∈ Z.aux_sym_8060, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => aux_sym_636 T p) hg
    simp only [sum_eq_of_mvpoly_poly_lem_5] at h0
    have hz : aux_sym_636 (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [aux_sym_636]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e₀ * MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e₀ * MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [h_step_12482 i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g aux_sym_6647) i

end aux_sym_5167.AuxNs5459
