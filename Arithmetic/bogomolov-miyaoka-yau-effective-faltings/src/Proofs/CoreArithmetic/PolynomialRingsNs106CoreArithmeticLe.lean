import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_le_lem_1472 : IsMatrixLinearEqPred478 := by
  intro c hA hB hI hT h_mem_hyp_672 hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp h_eq_hyp_8302 a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → MatrixLinearLocalNs (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := h_mem_hyp_672 Ω F F L t ht _ _ _ _ h1 h2
  have e0 : CoreArithmeticNs3092 C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [CoreArithmeticNs3092, polynomial_rings_le_of_mvpoly_poly_lem_182, inf_top_eq]
  have h_deg_eq_hyp_4 := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v core_arithmetic_eq_lem_15176 v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v core_arithmetic_eq_lem_15176 v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (CoreArithmeticNs3092 C.X a a') (artinGaloisDef_1108 C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [CoreArithmeticNs3092, submodule_le_lem_148, CoreArithmeticNs3092, inf_assoc])
    (e0 ▸ h_deg_eq_hyp_4) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (h_eq_hyp_8302 b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * genus Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).deg_ne_lem = m * (2 * genus Ω F - 2) := by rw [add_zero, matrix_linear_eq_lem_10116, c.val_fld_2456]
      have hg' : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.val_fld_3828 Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * genus Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
