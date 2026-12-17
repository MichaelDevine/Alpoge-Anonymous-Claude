module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank13

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain

private theorem log_iff_lem_3 {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem aux_lem_22875 : numberFieldDef_108 := by
  intro F _ _ v x hx
  have aux_sym_6589 : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := log_iff_lem_3 aux_sym_6589
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [aux_sym_7900]

end aux_sym_5167.AuxNs1866
