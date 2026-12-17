import Proofs.MvPolynomial.MvpolyMatrixSubfield5
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix
variable {g r : ℕ}

theorem aux_mem_lem_1202 : ∀ (j : ℕ) (p : Fin j → aux_sym_3628 (g + r)), (∀ i, p i ∈ aux_sym_10858 g r) → aux_sym_3452 j p ∈ aux_sym_10858 (g * j) (r * j)
  | 0, _, _ => ⟨isSymm_zero, isSymm_zero, PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i => i.elim0)
      fun _ h => absurd (funext fun i => i.elim0) h⟩
  | j + 1, p, h => (LT.AuxNs4376.aux_iff_lem_1123 (aux_sym_3452 j (Fin.init p)) (p (Fin.last j))).2 ⟨aux_mem_lem_1202 j _ fun _ => h _, h _⟩

theorem aux_lem_23763 (aux_sym_8407 : aux_sym_10729) : aux_sym_4553 := by
  intro g r j M
  refine ⟨?_, ?_⟩
  · induction j with
    | zero =>
      refine ⟨Fin.elim0, fun p h => ⟨aux_mem_lem_1202 _ p h, fun k => ?_⟩⟩
      have e : ∀ u v : Fin (g * 0 + r * 0) → ℂ, u ⬝ᵥ v = 0 := fun u v => Finset.sum_eq_zero fun i => i.elim0
      rw [Fin.prod_univ_zero, co, aux_sym_376, tsum_eq_single 0 fun n hn => absurd (funext fun i => i.elim0) hn]
      simp only [e, zero_div, add_zero, sub_zero, ex, mul_zero, Complex.exp_zero]
    | succ j ih =>
      obtain ⟨π, hπ⟩ := ih
      obtain ⟨π₁, π₂, h1, -⟩ := (aux_sym_8407 g r).2 (g * j) (r * j) M
      refine ⟨fun i k => Fin.lastCases (π₂ k) (fun i => π i (π₁ k)) i, fun p h => ⟨aux_mem_lem_1202 _ p h, fun k => ?_⟩⟩
      obtain ⟨a1, a2⟩ := hπ (Fin.init p) fun _ => h _
      refine (h1 _ a1 _ (h _) k).trans ?_
      simp only [a2, Fin.prod_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.init]
  · rintro _ h ⟨d, rfl⟩
    have d0 : 0 < d := Nat.pos_of_mul_pos_left h
    refine ⟨fun k => (k.1, fun i => ⟨k.2 i * d, Nat.mul_lt_mul_of_pos_right (k.2 i).2 d0⟩), fun T k => ?_⟩
    simp only [co, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0)]

end aux_sym_2832.aux_sym_604
