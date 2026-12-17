import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open MvPolynomial

variable {F : Type} [Field F]

private lemma aux_le_lem_1726 (v : AbsoluteValue F ℝ) (m : ℕ) : v (m : F) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    calc v ((m : F) + 1) ≤ v (m : F) + v 1 := v.add_le _ _
      _ ≤ m + 1 := by rw [map_one]; linarith

private lemma aux_le_lem_8665 (v : AbsoluteValue F ℝ) (a : ℤ) : v (a : F) ≤ a.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using aux_le_lem_1726 v m
  · simpa using aux_le_lem_1726 v m

private lemma prod_le_of_mvpoly_finset_lem_10 {ι α : Type} (v : AbsoluteValue F ℝ) (s : Finset α) (f : α → MvPolynomial ι F)
    (b : α → ℝ) (h : ∀ a ∈ s, ∃ m x, f a = monomial m x ∧ v x ≤ b a) :
    ∃ m x, ∏ a ∈ s, f a = monomial m x ∧ v x ≤ ∏ a ∈ s, b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by rw [Finset.prod_empty, ← C_apply, C_1], by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, x, hf, hx⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨m', x', hp, hx'⟩ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    refine ⟨m + m', x * x', ?_, ?_⟩
    · rw [Finset.prod_insert ha, hf, hp, monomial_mul_monomial]
    · rw [Finset.prod_insert ha, map_mul]
      exact mul_le_mul hx hx' (v.nonneg _) ((v.nonneg _).trans hx)

private lemma aeval_sum_le_of_mvpoly_lem_3 {σ ι : Type} (v : AbsoluteValue F ℝ) (φ : σ → MvPolynomial ι F) (B : ℝ)
    (hφ : ∀ l, ∃ m x, φ l = monomial m x ∧ v x ≤ B) (μ : σ →₀ ℕ) (a : ℤ) :
    ∃ m x, aeval φ (monomial μ a) = monomial m x ∧ v x ≤ v (a : F) * B ^ (μ.sum fun _ e => e) := by
  have aux_sym_8200 := prod_le_of_mvpoly_finset_lem_10 v μ.support (fun l => φ l ^ μ l) (fun l => B ^ μ l) fun l _ => by
    obtain ⟨m, x, hm, hx⟩ := hφ l
    exact ⟨μ l • m, x ^ μ l, by rw [hm, monomial_pow], by
      rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) hx _⟩
  obtain ⟨m, x, hm, hx⟩ := aux_sym_8200
  refine ⟨m, (a : F) * x, ?_, ?_⟩
  · rw [aeval_monomial, MvPolynomial.algebraMap_apply, algebraMap_int_eq, eq_intCast, Finsupp.prod, hm,
      C_mul_monomial]
  · rw [map_mul, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left hx (v.nonneg _)

private lemma coeff_aeval_le_of_mvpoly_lem_2 {σ ι : Type} (v : AbsoluteValue F ℝ) (φ : σ → MvPolynomial ι F) (B : ℝ)
    (hB : 1 ≤ B) (hφ : ∀ l, ∃ m x, φ l = monomial m x ∧ v x ≤ B) (P : MvPolynomial σ ℤ) (n : ℕ)
    (hP : P.totalDegree ≤ n) (μ : σ →₀ ℕ) (hμ : μ ∈ P.support) (γ : ι →₀ ℕ) :
    v ((aeval φ (monomial μ (P.coeff μ))).coeff γ) ≤ v (P.coeff μ : F) * B ^ n := by
  classical
  obtain ⟨m, x, hm, hx⟩ := aeval_sum_le_of_mvpoly_lem_3 v φ B hφ μ (P.coeff μ)
  have aux_sym_5406 : B ^ (μ.sum fun _ e => e) ≤ B ^ n := pow_le_pow_right₀ hB ((le_totalDegree hμ).trans hP)
  rw [hm, coeff_monomial]
  split_ifs
  · exact hx.trans (mul_le_mul_of_nonneg_left aux_sym_5406 (v.nonneg _))
  · rw [map_zero]; exact mul_nonneg (v.nonneg _) (by positivity)

private lemma aux_le_lem_8643 {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ) (n : ℕ)
    (hσ : Fintype.card σ ≤ n) (hP : P.totalDegree ≤ n) : P.support.card ≤ (n + 1) ^ n := by
  have hle : ∀ μ ∈ P.support, ∀ l, μ l ≤ n := by
    intro μ hμ l
    refine le_trans ?_ ((le_totalDegree hμ).trans hP)
    by_cases hl : l ∈ μ.support
    · exact Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _) hl
    · rw [Finsupp.mem_support_iff, not_not] at hl
      rw [hl]; exact Nat.zero_le _
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn (fun μ l => (⟨μ l % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
          fun μ hμ μ' hμ' h => Finsupp.ext fun l => by
            have hl := congrArg Fin.val (congrFun h l)
            dsimp only at hl
            rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle μ hμ l)),
              Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle μ' hμ' l))] at hl
    _ = (n + 1) ^ Fintype.card σ := by simp
    _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right n.succ_pos hσ

theorem aux_lem_22888 : cardCoeffISupDef := by
  intro κ τ F _ _ _ _ _ c z n S s r e v hcard hD i γ
  set B := max 1 (⨆ k, v (c k))
  have hB : 1 ≤ B := le_max_left _ _
  have hc : ∀ k, v (c k) ≤ B := fun k => (le_ciSup (f := fun k => v (c k)) (Finite.bddAbove_range _) k).trans (le_max_right _ _)
  set φ : κ ⊕ τ → MvPolynomial (Fin r) F :=
    Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩) with h_step_6776
  have hφ : ∀ l, ∃ m x, φ l = monomial m x ∧ v x ≤ B := by
    rintro (k | t)
    · exact ⟨0, c k, C_apply, hc k⟩
    · by_cases h : t = s
      · subst h
        exact ⟨0, 1, by simp [h_step_6776, ← C_apply], by simpa using hB⟩
      · exact ⟨Finsupp.single (e.symm ⟨t, h⟩) 1, 1, by simp [h_step_6776, h, X], by simpa using hB⟩
  set P := S.R (.inr (e i).1)
  have h_step_41736 := S.small _ ((hD _).2 (e i).2)
  have aux_sym_8921 : P.totalDegree ≤ n := h_step_41736.2.1
  have aux_sym_4200 : mvpolyAevalDef_72 c s e S.R i = ∑ μ ∈ P.support, aeval φ (monomial μ (P.coeff μ)) := by
    rw [mvpolyAevalDef_72, ← map_sum, ← as_sum]
  have h_step_12338 := coeff_aeval_le_of_mvpoly_lem_2 v φ B hB hφ P n aux_sym_8921
  rw [aux_sym_4200, coeff_sum]
  constructor
  · calc v (∑ μ ∈ P.support, (aeval φ (monomial μ (P.coeff μ))).coeff γ)
        ≤ ∑ μ ∈ P.support, v ((aeval φ (monomial μ (P.coeff μ))).coeff γ) := v.sum_le _ _
      _ ≤ ∑ _μ ∈ P.support, (n : ℝ) * B ^ n := Finset.sum_le_sum fun μ hμ => (h_step_12338 μ hμ γ).trans
          (mul_le_mul_of_nonneg_right ((aux_le_lem_8665 v _).trans (by exact_mod_cast h_step_41736.2.2 μ))
            (by positivity))
      _ = P.support.card * ((n : ℝ) * B ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1) ^ n : ℕ) * ((n : ℝ) * B ^ n) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast aux_le_lem_8643 P n (le_of_eq_of_le rfl hcard) aux_sym_8921) (by positivity)
      _ = auxDef_7239 n * B ^ n := by rw [auxDef_7239]; push_cast; ring
  · intro aux_sym_6589
    refine (aux_sym_6589.apply_sum_le).trans (Real.iSup_le (fun μ => (h_step_12338 μ.1 μ.2 γ).trans ?_) (by positivity))
    calc v (P.coeff μ.1 : F) * B ^ n ≤ 1 * B ^ n := mul_le_mul_of_nonneg_right
          (aux_sym_6589.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)) (by positivity)
      _ = B ^ n := one_mul _

end aux_sym_5167.AuxNs409.AuxNs3282
