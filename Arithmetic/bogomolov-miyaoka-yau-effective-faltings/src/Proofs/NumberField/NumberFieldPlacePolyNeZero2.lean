import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

noncomputable section

namespace aux_sym_5167.AuxNs436

open NumberField
open Fintype (card)

namespace AuxNs436

lemma aux_lem_1838 {F ι : Type} [Field F] [CharZero F] [Fintype ι] {s : ℕ} (u : Fin s → ι → F) (g : ℕ)
    (hι : card ι ≤ g) :
    ∃ n : ℕ, n ≤ g * s ∧ ∀ l, (∃ a, u a l ≠ 0) → ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l ≠ 0 := by
  classical
  set p : ι → Polynomial F := fun l => ∑ a : Fin s, Polynomial.monomial (a : ℕ) (u a l) with hp
  have heval : ∀ l (y : F), (p l).eval y = ∑ a : Fin s, y ^ (a : ℕ) * u a l := by
    intro l y
    simp only [hp, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have aux_sym_8036 : ∀ l, (∃ a, u a l ≠ 0) → p l ≠ 0 := by
    rintro l ⟨a, ha⟩ h
    apply ha
    have := congrArg (fun r => Polynomial.coeff r (a : ℕ)) h
    simpa [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have aux_sym_8921 : ∀ l, (p l).natDegree ≤ s := fun l =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => (Polynomial.natDegree_monomial_le _).trans a.2.le
  set R : Finset F := Finset.univ.biUnion fun l => (p l).roots.toFinset with hR
  have h_step_44942 : R.card ≤ g * s := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ l, ((p l).roots.toFinset).card ≤ ∑ _l : ι, s := Finset.sum_le_sum fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (aux_sym_8921 l))
      _ = card ι * s := by simp
      _ ≤ g * s := Nat.mul_le_mul_right _ hι
  set T : Finset F := (Finset.range (g * s + 1)).image fun n : ℕ => (n : F) with hT
  have h_step_13241 : T.card = g * s + 1 := by
    rw [hT, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨y, hyT, hyR⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := R) (t := T) (by omega)
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hyT
  refine ⟨n, by rw [Finset.mem_range] at hn; omega, fun l hl h => hyR ?_⟩
  rw [hR, Finset.mem_biUnion]
  refine ⟨l, Finset.mem_univ _, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (aux_sym_8036 l hl), Polynomial.IsRoot, heval]
  exact h

lemma log_le_of_exp_lem_22 {y B Λ : ℝ} (hy : 0 ≤ y) (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) (h : y ≤ B * Real.exp Λ) :
    Real.log y ≤ Real.log B + Λ := by
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    linarith [Real.log_nonneg hB]
  · calc Real.log y ≤ Real.log (B * Real.exp Λ) := Real.log_le_log h0 h
      _ = Real.log B + Λ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]

lemma aux_lem_5742 {y c Q N : ℝ} (aux_sym_2918 : Prop) {_ : Decidable aux_sym_2918} (hy0 : 0 ≤ y) (hy : y ≤ max 1 (c * Q))
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (hN : 1 ≤ N) (h_step_3798 : N ≤ Q) (hunit : ¬ aux_sym_2918 → c ≤ N⁻¹) :
    Real.log y - (if aux_sym_2918 then Real.log N else 0) ≤ Real.log Q - Real.log N := by
  have hQ : 1 ≤ Q := hN.trans h_step_3798
  have aux_sym_6804 : 0 < N := by linarith
  have h_step_2910 : N ≠ 0 := aux_sym_6804.ne'
  split_ifs with hp
  · suffices Real.log y ≤ Real.log Q by linarith
    rcases hy0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact Real.log_nonneg hQ
    · exact Real.log_le_log h (hy.trans (max_le hQ (mul_le_of_le_one_left (by linarith) hc)))
  · rw [sub_zero, ← Real.log_div (by linarith) h_step_2910]
    have h_step_17581 : 1 ≤ Q / N := by rw [le_div_iff₀ aux_sym_6804]; linarith
    rcases hy0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact Real.log_nonneg h_step_17581
    · refine Real.log_le_log h (hy.trans (max_le h_step_17581 ?_))
      rw [le_div_iff₀ aux_sym_6804]
      calc c * Q * N ≤ N⁻¹ * Q * N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hunit hp) (by linarith)) aux_sym_6804.le
        _ = Q := by field_simp

lemma sum_le_lem_233 {F : Type} [Field F] [NumberField F] {f g : FinitePlace F → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ S : Finset (FinitePlace F), ∑ w ∈ S, g w ≤ B) (h : ∀ w, f w ≤ g w) : ∑ᶠ w, f w ≤ B := by
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum f hf]
    exact (Finset.sum_le_sum fun w _ => h w).trans (hS _)
  · rw [finsum_of_infinite_support hf]
    exact hB

end AuxNs436

end aux_sym_5167.AuxNs436
