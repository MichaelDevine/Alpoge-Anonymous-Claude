import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem matrix_linear_ne_zero_lem_114 : IsMatrixLinearEqPred1616 := by
  intro hE hT hF hR L Ω F _ _ _ _ _ _ t hb hg C b S M hm h_step_hyp_22738 _ N' e u ζ γ G r q c ht h_step_hyp_26672 hrep hq hc
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.nat_deg_eq_of_lin_indep_deriv_lem.ne_zero j (by rw [h, zero_smul])
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span Ω (Set.range fun j => c j • q j) = C.X.R 2 0 := by
    rw [← hq.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact (Submodule.smul_mem_iff _ (hc0 j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨core_arithmetic_eq_lem_15176, hli, hs⟩ := hR L Ω F t hb hg C.X b S M hm h_step_hyp_22738 r _ mvpoly_poly_submodule_exists_lem_6 hq.on
  obtain ⟨f1, f2⟩ := hF L Ω F t hb hg C.X b S M hm
  have hn : ∀ j, ∃ n : ℕ, n < e ∧ matrixLinearDef_900 (b.1 (c j)) = n * matrixLinearDef_900 (b.1 u) := fun j => by
    obtain ⟨n, h⟩ := ht.int _ (hc j)
    obtain ⟨h1, h2⟩ := hq.size j
    rw [h] at h1 h2
    rw [← ht.size.2] at h2
    have h3 : (0 : ℝ) ≤ n := nonneg_of_mul_nonneg_left h1 ht.size.1
    have h4 : (n : ℝ) < e := lt_of_mul_lt_mul_right h2 ht.size.1.le
    lift n to ℕ using by exact_mod_cast h3
    exact ⟨n, by exact_mod_cast h4, by exact_mod_cast h⟩
  choose n coeff_ne_zero_of_val_lem hn using hn
  have h_le_hyp_352 : ∀ j, G.T (M.norm_le_lem_972 C.X 2 (c j • q j)) = ζ ^ n j • M.norm_le_lem_972 C.X 2 (c j • q j) := fun j => by
    have h1 := (hT L Ω t hb C.N N' b).2 e u ζ γ ht 1 (n j) (c j) (hc0 j) (hn j)
    rw [pow_one, one_mul] at h1
    rw [← f1 (prime_spectrum_ideal_norm_ideal_le_lem_2 C γ) G h_step_hyp_26672 (C.fix γ) _ (core_arithmetic_eq_lem_15176 j), ← f2 _ _ _ (core_arithmetic_eq_lem_15176 j) h1]
    congr 1
    change C.ρ γ _ = _
    rw [smul_smul, div_mul_cancel₀ _ (hc0 j), Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, hq.inv, Algebra.smul_def]
  obtain ⟨a1, a2⟩ := ((hE L _ e ζ _ _ hrep).2.2 _ _ n hli
    (fun j => hs ▸ Submodule.subset_span ⟨j, rfl⟩) h_le_hyp_352).2 hs
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
  refine ⟨?_, ?_⟩
  · rw [MatrixLinearNs34.A, a1, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mod_eq_of_lt (coeff_ne_zero_of_val_lem j), hn, ← ht.size.2]
    field_simp
  · rw [a2]
    congr 2
    ext j
    simp [Nat.mod_eq_of_lt (coeff_ne_zero_of_val_lem j), hn j, ht.size.1.ne']

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
