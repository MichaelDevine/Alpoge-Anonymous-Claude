import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldAlgHomFrequently

set_option autoImplicit false
namespace AuxNs2186.AuxNs3332.C
open AuxNs2186.C aux_sym_9017

theorem aux_sym_9711 (aux_sym_10069 : AuxNs2186.C.auxDef_4962) (aux_sym_1457 : AuxNs2186.C.auxDef_1838) (one : AuxNs2186.C.aux_sym_605) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.C.finsetProdDef_31 := by
  rintro n b aux_sym_1403 aux_sym_3389 ih k K _ _ _ _ fg σ _ _ z D aux_sym_4243 _ μ l' aux_sym_3939 aux_sym_3431 rfl aux_sym_3731 aux_sym_4494 lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have aux_sym_2756 : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact aux_sym_3389
    | succ d => rw [s1, s1]; exact aux_sym_1403 d.le_succ
  have h_step_31829 : ∀ d, 0 < β d := fun d => (s0.ge.trans (aux_sym_2756 d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (aux_sym_5222 h_step_31829) fun aux_sym_7269 => ?_, lw⟩
  obtain ⟨aux_sym_6060, tb, aux_sym_3479⟩ := aux_decl_194 fg aux_sym_4243.tb (aux_sym_3431 trivial)
  obtain ⟨E, aux_sym_9634, -⟩ := (aux_sym_7649 k (RatFunc K) aux_sym_6060 (Option σ) _ tb).1
  obtain ⟨v1, J, aux_sym_9461, g1, lo⟩ := aux_sym_10069 k K (RatFunc K) σ z D RatFunc.X E aux_sym_4243 RatFunc.adjoin_X aux_sym_9634 μ l aux_sym_4494 lw
  have aux_sym_9569 : ∀ c j, AuxNs402 D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ AuxNs402 D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have h_step_23458 : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := h_step_31829 d; positivity)
  refine aux_decl_297 h_step_31829 aux_sym_9461 lo (aux_sym_1457 k (RatFunc K) aux_sym_6060 aux_sym_3479 (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (AuxNs402 D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (h_step_23458 d))
    (fun d d' q => inv_anti₀ (h_step_23458 d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (aux_sym_2756 q)))))) fun F d j N aux_sym_10862 tr lt aux_sym_3336 aux_sym_3409 => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos aux_sym_9461 _)).not_ge this
  rw [inv_mul_le_iff₀' (h_step_23458 d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | aux_sym_3759
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_3336.ne'
  obtain ⟨ι, aux_sym_7635, aux_sym_4725, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, aux_sym_6438⟩, aux_sym_6135⟩ := aux_sym_3409
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E aux_sym_4243 RatFunc.adjoin_X aux_sym_9634 μ l F aux_sym_3939 (aux_sym_3431 trivial) aux_sym_3731 aux_sym_4494 lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N aux_sym_10862 tr
    (Nat.le_of_lt_succ lt) (h_step_31829 d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos aux_sym_3336 (mul_pos (mul_pos two_pos lw.1) aux_sym_9461))
    ((Nat.lt_mul_div_succ _ aux_sym_3759).le.trans_eq (mul_comm _ _)) ⟨ι, aux_sym_7635, aux_sym_4725, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (aux_sym_9569 _ j), aux_sym_6438⟩, aux_sym_6135⟩
  exact aux_sym_177 ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (aux_sym_2756 (Nat.le_of_lt_succ lt)))).trans_lt aux_sym_7269) ((least m q).trans le)

end AuxNs2186.AuxNs3332.C
