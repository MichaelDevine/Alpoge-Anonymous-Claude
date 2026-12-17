import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

namespace IntermediateFieldValuationNs55

theorem aux_eq_lem_15137 {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have aux_sym_8036 : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr aux_sym_8036)).mp c)

theorem nnreal_finset_le_of_valuation_lem {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (aux_sym_1982 : aux_sym_5630 (aux_decl_53 β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (aux_sym_377 X)) :
    aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have h_step_4685 : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg h_step_4685.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have h_step_52482 : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left h_step_4685
  have aux_sym_8200 : ∏ l, max ρ (aux_decl_53 β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [aux_decl_53, sub_self, map_zero, NNReal.coe_zero, max_eq_left h_step_4685.le, hM]
  have hgs : aux_sym_7356 (aux_decl_53 β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ aux_sym_1982
    exact le_ciSup (f := fun π : Fin s × Fin s => aux_sym_7356 (aux_decl_53 β) X b w φ (b π.1) (aux_decl_53 β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (aux_sym_377 X), aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (aux_sym_377 X) =>
      aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold aux_sym_7356 at hgs
  rw [aux_sym_8200, div_mul_cancel_left₀ h_step_4685.ne'] at hgs
  have aux_sym_5102 : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have h_step_34372 : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← h_step_34372, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) aux_sym_5102 _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem aux_sym_4869 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (aux_sym_6778 : traceAevalDef X ((φ * aux_sym_310 X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have h_step_21179 : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have h_step_31677 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * aux_sym_310 X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, h_step_21179, aux_sym_310,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at h_step_31677 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, h_step_21179, ← aux_sym_6778,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end IntermediateFieldValuationNs55

theorem aux_lem_26146 : auxDef_8032 := by
  intro _ hPow h_step_12883 aux_sym_9179 h_step_49374 k K _ _ _ _ X s b hB β N w V hN h_step_53245 hV φ hφ aux_sym_1982
  have : CharZero k := AuxNs699.fld_2218 (F := K)
  obtain ⟨h_step_11660, hfin, -⟩ := h_step_12883 k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => h_step_11660 (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have aux_sym_1206 : V.valuation (N.factorial : K) = 1 := by
    have aux_sym_6142 : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at h_step_53245; exact zero_ne_one h_step_53245
    rw [← map_natCast (algebraMap k K)]
    refine IntermediateFieldValuationNs55.aux_eq_lem_15137 V ((_root_.map_ne_zero _).mpr aux_sym_6142) ((hV _).mpr h_step_53245.le) ?_
    rw [← map_inv₀, hV, map_inv₀, h_step_53245, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN aux_sym_1206 ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨aux_sym_6778, aux_sym_8921⟩ := aux_sym_9179 k K X s b hB w φ hφ (j + 1)
  rw [IntermediateFieldValuationNs55.aux_sym_4869 X b hx w φ i (j + 1) aux_sym_6778]
  refine h_step_49374 k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine aux_sym_8921.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact IntermediateFieldValuationNs55.nnreal_finset_le_of_valuation_lem X b hB.inj β w φ aux_sym_1982 i j' hj' ⟨j, hj⟩

end aux_sym_5167.AuxNs6225.Val
