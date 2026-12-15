import Proofs.PolynomialRings.BPolynomialRingsStruct240

namespace ProjectiveVarieties.B

theorem val_lt_lem_240 : PolynomialRingsStruct298 → ValStruct74 := by
  intro _ R _ V π γ e val_iff_lem_160 ⟨h_eq_hyp_8246, h_step_hyp_35446, un⟩ fx polynomial_rings_eq_lem_5384 he ev
  have p0 : 0 < V.valuation π := (Valuation.pos_iff _).2 h_eq_hyp_8246
  have mem : ∀ x ∈ V, γ x ∈ V := fun x h => by
    simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 (polynomial_rings_eq_lem_5384 x h).le) h
  have tensorPower : ∀ (i : ℕ), ∀ x ∈ V, (γ ^ i) x ∈ V ∧ V.valuation ((γ ^ i) x - x) < 1 := fun i => by
    induction i with
    | zero => exact fun x h => ⟨h, by simp⟩
    | succ i ih =>
      refine fun x h => ?_
      rw [pow_succ', RingAut.mul_apply, ← sub_add_sub_cancel _ ((γ ^ i) x) x]
      exact ⟨mem _ (ih x h).1, V.valuation.map_add_lt (polynomial_rings_eq_lem_5384 _ (ih x h).1) (ih x h).2⟩
  have sum_le_lem_864 : ∀ i : ℕ, (γ ^ i) π = π := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, fx]
  have key : ∀ x ∈ V, ∀ n : ℕ, (γ x - x) / π ^ n ∈ V := fun x h n => by
    induction n with
    | zero => simpa using V.toSubring.sub_mem (mem x h) h
    | succ n ih =>
      have s : ∑ i ∈ Finset.range e, (γ ^ i) ((γ x - x) / π ^ n) = 0 := by
        simp only [map_div₀, map_pow, sum_le_lem_864, map_sub, ← RingAut.mul_apply, ← pow_succ, ← Finset.sum_div]
        rw [Finset.sum_range_sub fun i => (γ ^ i) x, he, pow_zero, sub_self, zero_div]
      have t := V.valuation.map_sum_lt (s := Finset.range e) one_ne_zero fun i _ => (tensorPower i _ ih).2
      rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        map_mul, ev, one_mul] at t
      rw [pow_succ, ← div_div, ← V.valuation_le_one_iff, map_div₀, div_le_one₀ p0]
      exact un _ t
  have fix : ∀ x ∈ V, γ x = x := fun x h => by
    let ϖ : V := ⟨π, (V.valuation_le_one_iff _).1 h_step_hyp_35446.le⟩
    have : (⟨γ x - x, V.toSubring.sub_mem (mem x h) h⟩ : V) ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal V ^ n := by
      refine Ideal.mem_iInf.2 fun n => ?_
      have := Ideal.mul_mem_left _ (⟨_, key x h n⟩ : V) (Ideal.pow_mem_pow ((V.valuation_lt_one_iff ϖ).2 h_step_hyp_35446) n)
      convert this using 1
      exact Subtype.ext (div_mul_cancel₀ _ (pow_ne_zero n h_eq_hyp_8246)).symm
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top] at this
    exact sub_eq_zero.1 (congrArg Subtype.val this)
  refine RingEquiv.ext fun x => (V.mem_or_inv_mem x).elim (fix x) fun h => inv_injective ?_
  rw [← map_inv₀, fix _ h]
  rfl

end ProjectiveVarieties.B
