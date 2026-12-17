import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_11011 : auxDef_8544 := by
  intro hS hA hR hO hK hC L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_step_54295, h_step_20114, -, -⟩ := hS L S
  obtain ⟨-, -, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, -⟩ := hK L S G e ζ lam D
  have hf : ∀ β ∈ S.aux_sym_1207, S.aux_sym_3399 (S.aux_sym_3399 β) = β ∧ S.aux_sym_3399 β ∈ S.aux_sym_1207 := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_step_20114 D.aux_sym_1380 β hn).2 hβ
    ⟨(h_step_54295 β hn h.1).2.2.1, h.2⟩
  have hfix : ∀ β : S.aux_sym_10325, G.aux_sym_34 β.1 → G.π β = β := fun β h => by
    have := h.2.2 β.2
    rwa [((hA L _ (S.X β.1)).1 β.2).1] at this
  have hΛ : 0 < lam β + lam (S.aux_sym_3399 β) := Nat.add_pos_left (D.len β (mem_filter.1 hβ).1).1 _
  have he : (0 : ℝ) < e := by exact_mod_cast D.pos
  obtain ⟨c1, -⟩ := hC L S G e ζ lam D β hβ
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · have := c1 1 1 1 (hfix β h1) h1 h2
    rw [((hA L _ (S.X _)).1 _).2, ((hA L _ (S.X _)).1 _).2, one_mul, one_mul] at this
    rw [aux_sym_3447, one_le_div he]
    exact_mod_cast Nat.le_of_dvd hΛ (D.prim.dvd_of_pow_eq_one _ this.symm)
  · rw [← (hf _ ((aux_sym_5555 β).2.2 hβ)).1, aux_sym_3657 β hβ, hfix _ h, (hf β hβ).1]
  · have h0 : (G.π ^ 2) β = β ∧ (G.π ^ 2) (S.aux_sym_3399 β) = S.aux_sym_3399 β := by
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← aux_sym_3657 β hβ]
      by_cases h3 : G.π β = β
      · rw [h3, h3, ← aux_sym_3657 β hβ, h3]
        exact ⟨rfl, rfl⟩
      · have h4 : G.π β = S.aux_sym_3399 β := by_contra fun h4 => h (mem_filter.2 ⟨hβ, h3, h4⟩)
        rw [h4, ← aux_sym_3657 β hβ, h4, (hf β hβ).1, h4]
        exact ⟨rfl, rfl⟩
    have one : ∀ γ ∈ S.aux_sym_1207, (G.π ^ 2) γ = γ → (G.aux_sym_34 γ.1 ∨ S.d γ.1 < 5000) →
        ∃ φ n, G.aux_sym_6738 2 γ.1 φ ∧ 0 < n ∧ n ≤ 80000 ∧ aux_sym_7321 φ γ.2 ^ n = 1 := fun γ hγ h5 aux_sym_10106 => by
      obtain ⟨φ, hφ⟩ := aux_sym_9236 2 γ.1 (by rw [← (aux_sym_5336 2 γ).1, h5])
      have hp := (aux_sym_4183 2 _ φ hφ).2.2 (mem_filter.1 hγ).2
      have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, D.pos, hp.pow⟩
      have ha : aux_sym_47 φ γ.2 = γ.2 := by
        have := (hφ.2.2 γ.2).symm.trans h5
        obtain ⟨i, P⟩ := γ
        simpa using this
      refine ⟨φ, orderOf φ, hφ, hfin.orderOf_pos, ?_, (hR L _ φ _ hfin ha).pow_eq_one⟩
      rcases aux_sym_10106 with aux_sym_10106 | aux_sym_10106
      · rw [← (aux_sym_4183 2 _ φ hφ).1 _ ((aux_sym_4183 1 _ 1 aux_sym_10106).2.1 2), one_pow, orderOf_one]
        norm_num
      · have : orderOf φ ≤ 16 * (S.d γ.1).toNat := hO L _ _ _ φ e ζ _ _ hp
        omega
    obtain ⟨φ, n, a1, a2, a3, aux_sym_6438⟩ := one β hβ h0.1 h1
    obtain ⟨φ', n', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := one _ (hf β hβ).2 h0.2 h2
    have h7 : ζ ^ (2 * (lam β + lam (S.aux_sym_3399 β)) * (n * n')) = 1 := by
      rw [pow_mul, ← c1 2 φ φ' h0.1 a1 aux_sym_8407, mul_pow, pow_mul, aux_sym_6438, mul_comm n, pow_mul, aux_sym_9087]
      simp
    have h_step_21241 := Nat.le_of_dvd (by positivity) (D.prim.dvd_of_pow_eq_one _ h7)
    have h_step_256 : e ≤ (lam β + lam (S.aux_sym_3399 β)) * 10 ^ 11 := by
      have := Nat.mul_le_mul_left (2 * (lam β + lam (S.aux_sym_3399 β))) (Nat.mul_le_mul a3 aux_sym_5404)
      omega
    rw [aux_sym_3447, div_le_div_iff₀ (by norm_num) he, one_mul]
    exact_mod_cast h_step_256

end aux_sym_5167.AuxNs6291.AuxNs3879
