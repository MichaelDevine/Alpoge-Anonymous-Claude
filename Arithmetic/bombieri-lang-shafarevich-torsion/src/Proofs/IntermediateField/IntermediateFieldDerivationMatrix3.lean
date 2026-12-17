import Proofs.General.AuxDefs9
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff

set_option autoImplicit false
open IntermediateField Set aux_sym_9017 aux_sym_9017.AuxNs4367 AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.K

theorem aux_sym_4170.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : AuxNs15 k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : AuxNs4344.auxDef_4888 O u i D ↔ aux_sym_2744 k O u i ∧ AuxNs2909 O (u i) ∧ AuxStruct153 u D := by
  refine ⟨fun ⟨tb, du, un, aux_sym_4713⟩ => ?_, fun ⟨aux_sym_3308, un, aux_sym_4243⟩ => ⟨aux_sym_3308.1, Matrix.ext fun a b => (aux_sym_4243.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (aux_iff_lem_249 O un.1).symm, aux_sym_3308.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, aux_sym_4713⟩, ⟨n0, l, fun a h => (aux_iff_lem_249 O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem aux_lem_1557 : AuxStruct310 → auxDef_4246 → AuxNs4344.auxDef_4246 := by
  intro o tb k K _ _ _ _ n m q z y μ π aux_sym_3939 top aux_sym_490 m1 fin h_step_47251 t0 t1
  have := aux_sym_7755 (AlgebraicClosure ℚ) k
  have fg : AuxNs15 k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, aux_sym_4243⟩ := aux_sym_53 o.aux_sym_7649 fg aux_sym_490
  obtain ⟨M, M0, g, aux_sym_6713, hg⟩ := tb k K n q z D y μ aux_sym_4243 ⟨top, m1, fin⟩ n m z π aux_sym_3939 aux_sym_490.isAlgebraic_field h_step_47251
    fun O u i D' aux_sym_3308 un aux_sym_4002 I => by
      obtain ⟨β, hβ, aux_sym_3389, e⟩ := aux_ne_zero_lem_662 z O
      have d := (aux_sym_4170.iff fg).2 ⟨aux_sym_3308, un, aux_sym_4002⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← aux_iff_lem_249 O (inv_ne_zero aux_sym_3389), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [aux_decl_828, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → AuxNs4344.AuxNs2025 k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨aux_sym_3308, un, aux_sym_4002⟩ := (aux_sym_4170.iff fg).1 d
    have aux_sym_8177 := (o.aux_sym_1466 k K fg _ O u i aux_sym_3308).1
    have h := ((o.aux_sym_9394 k K fg _ z D aux_sym_4243 O aux_sym_8177).2.1 u i M _ _ aux_sym_3308 un).1
      ((hg O aux_sym_8177 _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨aux_sym_3336, aux_sym_4775⟩ := aux_sym_9735 o.aux_sym_7649 aux_sym_4243 aux_sym_4002
    have aux_sym_7167 : aux_sym_7980 D z = 1 := by
      rw [aux_sym_7980, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (aux_sym_4243.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← aux_iff_lem_249 O (pow_ne_zero _ aux_sym_3336)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (aux_sym_7980 D u)⁻¹ from eq_inv_of_mul_eq_one_right ((aux_sym_4775 z).symm.trans aux_sym_7167)]
    ring
  exact ⟨M, M0, g, aux_sym_6713, by simpa using key 1 fun O => (map_one _).trans_le (aux_le_lem_338 _ _), fun a => key _ fun O => aux_le_lem_7029 z O a⟩

end aux_sym_7646.K
