module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure656

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem ConvexMeasureNs2038.matrix_linear_le_lem_42 (h : ConvexMeasureNs2038 sh) (c : Γ) (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ => h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem convex_measure_eq_of_prime_lem_42 {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    logPrimeSumDef_2 a = logPrimeSumDef_2 b := by
  funext X
  unfold logPrimeSumDef_2
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hab p (Finset.mem_filter.1 hp).2]

theorem convex_measure_eq_of_prime_lem_44 {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    artinGaloisDef_626 a α = artinGaloisDef_626 b α := by
  unfold artinGaloisDef_626 integralDef_38
  rw [convex_measure_eq_of_prime_lem_42 hab]

theorem prime_sum_le_lem_10 : artinGaloisDef_626 (fun _ => 1) 1 = convexMeasureDef_586 := by
  unfold artinGaloisDef_626 convexMeasureDef_586 integralDef_38 integralDef_6
    logPrimeSumDef_2 primeSumDef_8
  simp only [one_mul]

theorem ConvexMeasureNs2038.prime_sum_le_lem (h : ConvexMeasureNs2038 sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => h.1 c p]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem ConvexMeasureNs2038.prime_supp_sum_eq_lem (h : ConvexMeasureNs2038 sh) :
    (Function.support fun p : ℕ => if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
  exact ⟨hp.1, fun h1 => hp.2 (by rw [h1]; ring)⟩

theorem prime_card_sum_eq_lem [Nonempty Γ] (h : ConvexMeasureNs2038 sh) {t : ℝ} (ht : 0 ≤ t) :
    convexMeasureDef_586 t = ∑ c, artinGaloisDef_626 (sh c) (1 / Fintype.card Γ) t +
      artinGaloisDef_626 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hsum := sum_mem_lem_1386 (ι := Option Γ) Finset.univ
    (a := fun i => Option.elim i (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i => Option.elim i 0 fun _ => 1 / (Fintype.card Γ : ℝ))
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_sum_le_lem p).1 | exact h.1 _ p)
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_sum_le_lem p).2 | exact h.matrix_linear_le_lem_42 _ p)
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
  rw [hα, convex_measure_eq_of_prime_lem_44 1 (b := fun _ => 1) (fun p hp => by simp [hp]),
    prime_sum_le_lem_10] at hsum
  rw [hsum, add_comm]

end AnalyticZeroFree
