module

public import Proofs.Measure.MeasureIntegralNumberFieldExists

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem AuxNs6334.aux_lem_507 (h : AuxNs6334 sh) (c : Γ) (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ => h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem eq_of_prime_lem_101 {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    primeLogFinsetDef a = primeLogFinsetDef b := by
  funext X
  unfold primeLogFinsetDef
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hab p (Finset.mem_filter.1 hp).2]

theorem eq_of_prime_lem_111 {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    auxDef_5374 a α = auxDef_5374 b α := by
  unfold auxDef_5374 integralDef_8
  rw [eq_of_prime_lem_101 hab]

theorem aux_eq_lem_5108 : auxDef_5374 (fun _ => 1) 1 = auxDef_9133 := by
  unfold auxDef_5374 auxDef_9133 integralDef_8 integralExpDef_2
    primeLogFinsetDef primeLogFinsetDef_12
  simp only [one_mul]

theorem AuxNs6334.prime_sum_le_lem (h : AuxNs6334 sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => h.1 c p]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem AuxNs6334.prime_sum_lem (h : AuxNs6334 sh) :
    (Function.support fun p : ℕ => if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
  exact ⟨hp.1, fun h1 => hp.2 (by rw [h1]; ring)⟩

theorem prime_card_eq_lem [Nonempty Γ] (h : AuxNs6334 sh) {t : ℝ} (ht : 0 ≤ t) :
    auxDef_9133 t = ∑ c, auxDef_5374 (sh c) (1 / Fintype.card Γ) t +
      auxDef_5374 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hsum := sum_mem_of_finset_lem_48 (ι := Option Γ) Finset.univ
    (a := fun i => Option.elim i (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i => Option.elim i 0 fun _ => 1 / (Fintype.card Γ : ℝ))
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_sum_le_lem p).1 | exact h.1 _ p)
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_sum_le_lem p).2 | exact h.aux_lem_507 _ p)
    (fun i => by cases i <;> simp only [Option.elim] <;> first | exact le_rfl | positivity)
    (fun i => by
      cases i <;> simp only [Option.elim]
      · exact zero_le_one
      · rw [div_le_one hn]
        exact_mod_cast Fintype.card_pos)
    ht
  simp only [Fintype.sum_option, Option.elim] at hsum
  have hα : (0 : ℝ) + ∑ _c : Γ, 1 / (Fintype.card Γ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add, mul_one_div_cancel hn.ne']
  rw [hα, eq_of_prime_lem_111 1 (b := fun _ => 1) (fun p hp => by simp [hp]),
    aux_eq_lem_5108] at hsum
  rw [hsum, add_comm]

end aux_sym_9833
