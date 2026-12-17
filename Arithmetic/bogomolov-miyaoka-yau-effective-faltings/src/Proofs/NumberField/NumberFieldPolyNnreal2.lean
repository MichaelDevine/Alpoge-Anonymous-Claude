import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

theorem aux_lem_20297 : auxDef_6944 := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m aux_sym_6589 hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.aux_sym_8556 aux_sym_7787 v fun n => aux_sym_6589.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, aux_sym_1112⟩ := T.aux_sym_1900 aux_sym_7787 K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, aux_sym_1247⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have aux_sym_2187 := (aux_sym_1247 m φ).1 (hL _ l1)
  rw [aux_sym_7356] at aux_sym_1112
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (aux_sym_377 X),
    aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have aux_sym_6713 : ∀ p, v (p.eval (Q.val X.x)) ≤ aux_sym_3533 (aux_decl_53 β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly aux_sym_7787 β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (aux_sym_6713 _)) _
  have k := (h1 v e (fun i => (aux_sym_79 X ((φ * aux_sym_310 X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (aux_sym_377 X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (aux_sym_6713 _)) t0 (by positivity)] at this
    exact (aux_sym_6713 _).trans (mod_cast this)).2 aux_sym_6589
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have aux_sym_5336 : v N.factorial ≤ v (aux_sym_377 X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (aux_sym_6589.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (aux_decl_53 β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at aux_sym_1112
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ aux_sym_1112) (by positivity)) aux_sym_2187
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right aux_sym_5336 (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end aux_sym_5167.AuxNs6225.AuxNs9
