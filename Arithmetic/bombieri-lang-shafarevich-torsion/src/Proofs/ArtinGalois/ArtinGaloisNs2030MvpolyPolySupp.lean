module
public import Proofs.ArtinGalois.ArtinGaloisNs2030LinIndepSum

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs2030
open MvPolynomial

namespace ArtinGaloisNs1658

variable {k E : Type} [Field k] [Field E] [Algebra k E] {σ : Type}

private def mvpolyPolySuppDef_40 (μ : E →ₗ[k] k) (F : MvPolynomial σ E) : MvPolynomial σ k :=
  ∑ d ∈ F.support, monomial d (μ (F.coeff d))

private theorem coeff_eq_of_mvpoly_poly_lem_50 (μ : E →ₗ[k] k) (F : MvPolynomial σ E) (d : σ →₀ ℕ) :
    (mvpolyPolySuppDef_40 μ F).coeff d = μ (F.coeff d) := by
  classical
  simp only [mvpolyPolySuppDef_40, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, map_zero]

private theorem artin_galois_eq_of_mvpoly_poly_lem_290 (μ : E →ₗ[k] k) (F : MvPolynomial σ E) (α : σ → k) :
    eval α (mvpolyPolySuppDef_40 μ F) = μ (eval (fun i => algebraMap k E (α i)) F) := by
  conv_rhs => rw [F.as_sum]
  simp only [mvpolyPolySuppDef_40, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : (d.prod fun i e => algebraMap k E (α i) ^ e) = algebraMap k E (d.prod fun i e => α i ^ e) := by
    simp [map_finsuppProd]
  rw [h, mul_comm (F.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem artin_galois_eq_of_mvpoly_poly_lem_2 (α : σ → k) (F : MvPolynomial σ k) :
    eval (fun i => algebraMap k E (α i)) (map (algebraMap k E) F) = algebraMap k E (eval α F) := by
  induction F using MvPolynomial.induction_on <;> simp_all

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_2 [Infinite k] {F : MvPolynomial σ E}
    (h : ∀ α : σ → k, eval (fun i => algebraMap k E (α i)) F = 0) : F = 0 := by
  refine MvPolynomial.ext _ _ fun d => ?_
  change F.coeff d = 0
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun μ => ?_
  have h0 : mvpolyPolySuppDef_40 μ F = 0 := MvPolynomial.funext fun α => by
    rw [artin_galois_eq_of_mvpoly_poly_lem_290, h, map_zero, map_zero]
  rw [← coeff_eq_of_mvpoly_poly_lem_50, h0]; rfl

private theorem mvpoly_poly_sum_exists_lem_16 {Ω : Type} [Field Ω] [Algebra k Ω] {g : ℕ} (t : Fin g → Ω) {z : Ω}
    (hz : IsIntegral (IntermediateField.adjoin k (Set.range t)) z) :
    ∃ (m : ℕ) (r : ℕ → MvPolynomial (Fin g) k), aeval t (r m) ≠ 0 ∧
      ∑ l ∈ Finset.range (m + 1), aeval t (r l) * z ^ l = 0 := by
  classical
  obtain ⟨f, h_step_hyp_18768, hf⟩ := hz
  have h_eq_hyp_7502 : ∀ l, ∃ a b : MvPolynomial (Fin g) k, aeval t b ≠ 0 ∧
      ((f.coeff l : IntermediateField.adjoin k (Set.range t)) : Ω) = aeval t a / aeval t b := by
    intro l
    obtain ⟨x, hx, y, hy, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (f.coeff l).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hx hy
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hx
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 hy
    by_cases hb : aeval t b = 0
    · exact ⟨0, 1, by simp, by rw [he, hb]; simp⟩
    · exact ⟨a, b, hb, he⟩
  choose a b hb hab using h_eq_hyp_7502
  have key : ∀ l ∈ Finset.range (f.natDegree + 1),
      aeval t (a l * ∏ j ∈ (Finset.range (f.natDegree + 1)).erase l, b j) =
        (∏ j ∈ Finset.range (f.natDegree + 1), aeval t (b j)) * (f.coeff l : Ω) := by
    intro l hl
    rw [hab l, ← Finset.mul_prod_erase _ _ hl, map_mul, map_prod]
    field_simp [hb l]
  refine ⟨f.natDegree, fun l => a l * ∏ j ∈ (Finset.range (f.natDegree + 1)).erase l, b j, ?_, ?_⟩
  · beta_reduce
    rw [key _ (by simp), h_step_hyp_18768.coeff_natDegree]
    simpa using Finset.prod_ne_zero_iff.2 fun j _ => hb j
  · beta_reduce
    have h2 : ∑ l ∈ Finset.range (f.natDegree + 1),
        ((f.coeff l : IntermediateField.adjoin k (Set.range t)) : Ω) * z ^ l = 0 := by
      rw [← hf, Polynomial.eval₂_eq_sum_range]; rfl
    rw [Finset.sum_congr rfl fun l hl => by rw [key l hl, mul_assoc], ← Finset.mul_sum, h2, mul_zero]

end ArtinGaloisNs1658

open ArtinGaloisNs1658 in
public theorem artin_galois_eq_lem_672 : ArtinGaloisNs1658 := by
  intro k E Ω _ _ _ _ _ _ _ _ g t ht z hz hzi
  obtain ⟨x, hx, y, hy, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hx hy
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hx
  obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hy
  by_cases h_step_hyp_45786 : aeval t Q = 0
  · rw [h_step_hyp_45786, div_zero]; exact zero_mem _
  have hQ : Q ≠ 0 := fun h => h_step_hyp_45786 (by rw [h, map_zero])
  obtain ⟨m, r, hrm, hrel⟩ := mvpoly_poly_sum_exists_lem_16 t hzi
  have hinj : ∀ F : MvPolynomial (Fin g) E, aeval t F = 0 → F = 0 := ht.eq_zero_of_aeval_eq_zero
  have mvpoly_poly_coeff_eq_lem_106 : ∀ F : MvPolynomial (Fin g) k, aeval t (map (algebraMap k E) F) = aeval t F := fun F => by
    rw [MvPolynomial.aeval_map_algebraMap]
  have hH : ∑ l ∈ Finset.range (m + 1), map (algebraMap k E) (r l) * P ^ l * Q ^ (m - l) = 0 := by
    apply hinj
    have h_val_hyp_196 : aeval t P = aeval t P / aeval t Q * aeval t Q := (div_mul_cancel₀ _ h_step_hyp_45786).symm
    simp only [map_sum, map_mul, map_pow, mvpoly_poly_coeff_eq_lem_106]
    rw [h_val_hyp_196]
    calc ∑ l ∈ Finset.range (m + 1), aeval t (r l) * (aeval t P / aeval t Q * aeval t Q) ^ l * aeval t Q ^ (m - l)
        = ∑ l ∈ Finset.range (m + 1), aeval t (r l) * (aeval t P / aeval t Q) ^ l * aeval t Q ^ m :=
          Finset.sum_congr rfl fun l hl => by
            have e : aeval t Q ^ m = aeval t Q ^ (m - l) * aeval t Q ^ l := by
              rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
            rw [e]; ring
      _ = 0 := by rw [← Finset.sum_mul, hrel, zero_mul]
  have h_step_hyp_58940 : ∀ α : Fin g → k, eval (fun i => algebraMap k E (α i)) Q ≠ 0 → eval α (r m) ≠ 0 →
      ∃ c : k, eval (fun i => algebraMap k E (α i)) P = algebraMap k E c * eval (fun i => algebraMap k E (α i)) Q := by
    intro α h_step_hyp_19758 h_step_hyp_29964
    have h_val_hyp_196 : eval (fun i => algebraMap k E (α i)) P =
        eval (fun i => algebraMap k E (α i)) P / eval (fun i => algebraMap k E (α i)) Q *
          eval (fun i => algebraMap k E (α i)) Q := (div_mul_cancel₀ _ h_step_hyp_19758).symm
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (eval fun i => algebraMap k E (α i)) hH
    simp only [map_sum, map_mul, map_pow, map_zero, artin_galois_eq_of_mvpoly_poly_lem_2] at matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [h_val_hyp_196] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have hsum : ∑ l ∈ Finset.range (m + 1), algebraMap k E (eval α (r l)) *
        (eval (fun i => algebraMap k E (α i)) P / eval (fun i => algebraMap k E (α i)) Q) ^ l = 0 := by
      have h_eq_hyp_5318 : eval (fun i => algebraMap k E (α i)) Q ^ m ≠ 0 := pow_ne_zero _ h_step_hyp_19758
      refine (mul_eq_zero.1 (?_ : _ * eval (fun i => algebraMap k E (α i)) Q ^ m = 0)).resolve_right h_eq_hyp_5318
      rw [Finset.sum_mul, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
      refine Finset.sum_congr rfl fun l hl => ?_
      have e : eval (fun i => algebraMap k E (α i)) Q ^ m = eval (fun i => algebraMap k E (α i)) Q ^ (m - l) *
          eval (fun i => algebraMap k E (α i)) Q ^ l := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      rw [e]; ring
    let f : Polynomial k := ∑ l ∈ Finset.range (m + 1), Polynomial.C (eval α (r l)) * Polynomial.X ^ l
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      intro h
      apply h_step_hyp_29964
      have := congrArg (Polynomial.coeff · m) h
      simpa [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] using this
    have hfu : Polynomial.aeval (eval (fun i => algebraMap k E (α i)) P / eval (fun i => algebraMap k E (α i)) Q)
        f = 0 := by
      simpa [f, map_sum, Polynomial.aeval_C, Polynomial.aeval_X] using hsum
    have hint : IsIntegral k (eval (fun i => algebraMap k E (α i)) P / eval (fun i => algebraMap k E (α i)) Q) :=
      (show IsAlgebraic k _ from ⟨f, core_arithmetic_eq_zero_lem_46, hfu⟩).isIntegral
    have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 (Polynomial.natDegree_eq_of_degree_eq_some hd)
    exact ⟨c, by rw [hc]; exact h_val_hyp_196⟩
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.ne_zero_iff.1 hQ
  obtain ⟨μ, hμ⟩ : ∃ μ : E →ₗ[k] k, μ (Q.coeff d₀) ≠ 0 := by
    by_contra h
    exact hd₀ ((Module.forall_dual_apply_eq_zero_iff k _).1 fun μ => not_not.1 fun hμ => h ⟨μ, hμ⟩)
  have hQ' : mvpolyPolySuppDef_40 μ Q ≠ 0 := fun h => hμ (by rw [← coeff_eq_of_mvpoly_poly_lem_50, h]; rfl)
  have hG : (P * map (algebraMap k E) (mvpolyPolySuppDef_40 μ Q) - Q * map (algebraMap k E) (mvpolyPolySuppDef_40 μ P)) * Q *
      map (algebraMap k E) (r m) = 0 := by
    refine artin_galois_eq_zero_of_mvpoly_poly_lem_2 (k := k) fun α => ?_
    simp only [map_mul, map_sub, artin_galois_eq_of_mvpoly_poly_lem_2]
    by_cases h_step_hyp_19758 : eval (fun i => algebraMap k E (α i)) Q = 0
    · simp [h_step_hyp_19758]
    by_cases h_step_hyp_29964 : eval α (r m) = 0
    · simp [h_step_hyp_29964]
    obtain ⟨c, hc⟩ := h_step_hyp_58940 α h_step_hyp_19758 h_step_hyp_29964
    have hP' : μ (eval (fun i => algebraMap k E (α i)) P) = c * μ (eval (fun i => algebraMap k E (α i)) Q) := by
      rw [hc, ← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [artin_galois_eq_of_mvpoly_poly_lem_290, artin_galois_eq_of_mvpoly_poly_lem_290, hP', hc, map_mul]
    ring
  have hPQ : P * map (algebraMap k E) (mvpolyPolySuppDef_40 μ Q) = Q * map (algebraMap k E) (mvpolyPolySuppDef_40 μ P) := by
    have hr0 : map (algebraMap k E) (r m) ≠ 0 := fun h => hrm (by rw [← mvpoly_poly_coeff_eq_lem_106, h, map_zero])
    rcases mul_eq_zero.1 hG with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hQ
    · exact absurd h hr0
  have h_step_hyp_57230 : aeval t (mvpolyPolySuppDef_40 μ Q) ≠ 0 := by
    rw [← mvpoly_poly_coeff_eq_lem_106]
    intro h
    exact hQ' (MvPolynomial.map_injective _ (algebraMap k E).injective (by rw [hinj _ h, map_zero]))
  have ht' := congrArg (aeval t) hPQ
  simp only [map_mul, mvpoly_poly_coeff_eq_lem_106] at ht'
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval]
  refine ⟨aeval t (mvpolyPolySuppDef_40 μ P), (AlgHom.mem_range _).2 ⟨_, rfl⟩, aeval t (mvpolyPolySuppDef_40 μ Q),
    (AlgHom.mem_range _).2 ⟨_, rfl⟩, ?_⟩
  rw [div_eq_div_iff h_step_hyp_45786 h_step_hyp_57230]
  linear_combination ht'

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs2030
