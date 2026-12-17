import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly51
import Proofs.IntermediateField.IntermediateFieldMvpolyAevalIff

set_option autoImplicit false

open MvPolynomial aux_sym_4033 aux_sym_7646.D

namespace aux_sym_7646.K

theorem IntermediateFieldValuationNs2.frames (aux_sym_6746 : auxDef_6560) : intermediateFieldMvpolyAevalDef_11 fun K _ _ _ _ _ _ _ x ψ τ _ => ∃ (M : ℕ) (f : K), f ≠ 0 ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ ρ, Frame ℚ O {z | aux_sym_8606 ψ O x → O.valuation z = 1} τ ρ ∧
      ∀ i, f * aux_sym_62 τ i * ρ ^ M ∈ O := by
  intro K ι _ _ _ s p m x ψ τ π top aux_sym_5436 h_step_47251 fr
  have hT : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) ''
      {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔ aux_sym_8606 ψ O x) := by
    refine fun O aux_sym_7136 => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩
    · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
      have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
        induction P using MvPolynomial.induction_on with
        | C c => rw [aeval_C]; exact aux_sym_7136 c
        | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
        | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
      have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
      rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
      exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
    · rw [z, map_zero] at e
      exact zero_ne_one e
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  obtain ⟨M, f, aux_sym_1305, h⟩ := aux_sym_6746 K p m _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range x, top⟩)
    ((Set.toFinite {l | aeval x (ψ l) ≠ 0}).image fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) (by
      rintro _ ⟨l, -, rfl⟩
      exact ⟨(Set.finite_range x).insert _, top_unique (top.ge.trans
        (IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)))⟩) aux_sym_5436 h_step_47251 fun O aux_sym_7136 => by
      simpa only [hT O aux_sym_7136, aux_sym_8606] using fr O aux_sym_7136
  exact ⟨M, f, aux_sym_1305, fun O aux_sym_7136 => by simpa only [hT O aux_sym_7136] using h O aux_sym_7136⟩

theorem aux_lem_2380 (aux_sym_6746 : auxDef_6560) (aux_sym_6313 : auxDef_12995) : auxDef_7014 := by
  intro K ι _ _ _ s p m x ψ τ π top aux_sym_5436 h_step_47251 fr
  obtain ⟨M, f, aux_sym_1305, h⟩ := IntermediateFieldValuationNs2.frames aux_sym_6746 K ι s p m x ψ τ π top aux_sym_5436 h_step_47251 fr
  exact aux_sym_6313 K ι s p M x ψ τ f top aux_sym_5436 aux_sym_1305 h

theorem aux_lem_17976 (aux_sym_6746 : auxDef_6560) (aux_sym_10434 : intermediateFieldNumberFieldFinrankDef_38) : B.numberFieldMvpolyFinrankDef_20 := by
  intro K ι _ _ _ s p m x ψ τ π top aux_sym_5436 h_step_47251 fr u₀ w r hw
  by_cases c : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, 0, by simp, fun F _ _ y M _ M0 on _ good => ?_⟩
    obtain ⟨-, l, e⟩ := good ⊤ (le_antisymm ((ValuationSubring.valuation_le_one_iff ⊤ (M : F)).2 trivial) (by
      have := (ValuationSubring.valuation_le_one_iff ⊤ (M : F)⁻¹).2 trivial
      rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 M0.ne'))] at this))
    rw [on _ (not_not.1 fun n => c ⟨l, n⟩), map_zero] at e
    exact absurd e zero_ne_one
  obtain ⟨M, f, aux_sym_1305, h⟩ := IntermediateFieldValuationNs2.frames aux_sym_6746 K ι s p m x ψ τ π top aux_sym_5436 h_step_47251 fr
  obtain ⟨u, w', u0, hw', hb⟩ := aux_sym_10434 K ι s p M x ψ τ f top c aux_sym_5436 aux_sym_1305 h
  obtain ⟨c, hb⟩ := hb r
  refine ⟨u, c, u0, fun F _ _ y N hr aux_sym_3759 on ne good a => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ne
  have e := on (w a * u - w' a * u₀) (by rw [map_sub, map_mul, map_mul, hw, hw']; ring)
  rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff ne.2 ne.1] at e
  exact e ▸ hb F y N hr aux_sym_3759 on ne.1 good a

theorem aux_lem_30073 (h : B.numberFieldMvpolyFinrankDef_20) : numberFieldMvpolyFinrankDef_9 := by
  intro K ι _ _ _ s p m x ψ τ π top aux_sym_5436 h_step_47251 fr u₀ w r j hw
  obtain ⟨u, c, u0, hb⟩ := h K ι s p m x ψ τ π top aux_sym_5436 h_step_47251 fr u₀ w r hw
  exact ⟨u, c, u0, fun F _ _ y M a b d e g i => (hb F y M a b d e g i).trans (le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (by positivity)))⟩

end aux_sym_7646.K
