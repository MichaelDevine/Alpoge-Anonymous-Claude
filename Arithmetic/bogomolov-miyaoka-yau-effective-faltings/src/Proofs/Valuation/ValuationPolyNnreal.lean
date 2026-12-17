import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Polynomial
open scoped NNReal

namespace ValuationPolyNs2

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def nnrealDef_35 : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem aux_eq_lem_9852 (a : k) : nnrealDef_35 β a = (β a : ℝ) := rfl

theorem aux_lem_20037 : IsNonarchimedean (nnrealDef_35 β) := by
  intro a b
  simp only [aux_eq_lem_9852]
  exact_mod_cast β.map_add a b

theorem aux_eq_lem_16311 (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    aux_sym_3533 (aux_decl_53 β) p c ρ = (taylor c p).gaussNorm (nnrealDef_35 β) ρ := by
  unfold aux_sym_3533
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (nnrealDef_35 β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (nnrealDef_35 β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => aux_decl_53 β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (nnrealDef_35 β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (nnrealDef_35 β) hρ j

theorem aux_sym_10893 (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem eq_of_poly_lem_188 (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem aux_le_lem_10105 (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ aux_sym_3533 (aux_decl_53 β) p c ρ := by
  rw [aux_eq_lem_16311 β p c hρ]
  exact (taylor c p).le_gaussNorm (nnrealDef_35 β) hρ j

theorem aux_sym_6565 (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, aux_sym_3533 (aux_decl_53 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [aux_eq_lem_16311 β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (nnrealDef_35 β) ρ

end ValuationPolyNs2

open ValuationPolyNs2 in
theorem aux_lem_23522 : auxDef_1312 := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨aux_le_lem_10105 β c h0, aux_sym_6565 β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [aux_eq_lem_16311 β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [aux_eq_lem_9852] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [aux_eq_lem_16311 β _ c h0, aux_eq_lem_16311 β p c h0, aux_eq_lem_16311 β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (aux_lem_20037 β) h0 _ _
  · intro p q
    rw [aux_eq_lem_16311 β _ c h0, aux_eq_lem_16311 β p c h0, aux_eq_lem_16311 β q c h0, taylor_mul]
    exact gaussNorm_mul (aux_lem_20037 β) hρ _ _
  · intro a
    rw [aux_eq_lem_16311 β _ c h0, taylor_C, gaussNorm_C, aux_eq_lem_9852]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := aux_sym_6565 β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := aux_le_lem_10105 β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := aux_le_lem_10105 β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := aux_sym_6565 β c h0 (derivative p)
    rw [hj, eq_of_poly_lem_188, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := aux_sym_10893 β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ aux_sym_3533 (aux_decl_53 β) p c ρ := aux_le_lem_10105 β c h0 p (j + 1)

end aux_sym_5167.AuxNs6225.Val
