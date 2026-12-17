import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

section h_step_53810

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_lt_lem_456 {R : Set K} (O : ValuationSubring K)
    (hR : R ⊆ (O : Set K)) {ι : Type} [Fintype ι] {z : ι → K} (hz : ∀ l, O.valuation (z l) < 1)
    {w : K} (hw : w ∈ aux_decl_369 R z) : O.valuation w < 1 := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hR (hc l)))).trans_lt (hz l)

theorem lt_of_option_lem {X : AuxNs400 L K} (Δ : AuxNs4000 X) {n : ℕ}
    {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.aux_sym_7565 b)} {z : Fin n → K}
    {ι : Fin Δ.count → Option (Fin n)} (hA : AuxNs4806 Δ b q z ι) (O : ValuationSubring K)
    (hO : X.aux_sym_5398 b q ⊆ (O : Set K)) (j : Fin Δ.count)
    (hj : ∃ b', (∀ i, X.x i / X.x b' ∈ O) ∧ ∀ l, O.valuation (aux_sym_4716 Δ b' j l) < 1) :
    ∃ i, ι j = some i ∧ O.valuation (z i) < 1 := by
  obtain ⟨b', -, hb'⟩ := hj
  have heq : ∀ l, O.valuation (aux_sym_4716 Δ b j l) < 1 := by
    intro l
    have hr : X.x b' / X.x b ∈ O := hO (aux_mem_lem_2205 q (aux_mem_lem_2109 X b b'))
    have h : aux_sym_4716 Δ b j l = aux_sym_4716 Δ b' j l * (X.x b' / X.x b) ^ Δ.deg j := by
      have aux_sym_989 := X.x_ne b
      have h_step_1158 := X.x_ne b'
      unfold aux_sym_4716
      rw [div_pow, div_mul_div_comm, mul_comm (X.x b' ^ _) (X.x b ^ _),
        mul_div_mul_right _ _ (pow_ne_zero _ h_step_1158)]
    rw [h, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hb' l)
    rw [map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff _).2 hr) _
  have key : ∀ w, w ∈ aux_decl_369 (X.aux_sym_5398 b q) ![(ι j).elim 1 z] → O.valuation w < 1 :=
    fun w hw => aux_lt_lem_456 O hO heq (by rw [hA.ideal j]; exact hw)
  cases hi : ι j with
  | none =>
    have h1 := key 1 (by rw [hi]; simpa using aux_mem_lem_1708 q ![(1 : K)] 0)
    simp at h1
  | some i =>
    exact ⟨i, rfl, key (z i) (by rw [hi]; simpa using aux_mem_lem_1708 q ![z i] 0)⟩

theorem of_derivation_lem_268 {n : ℕ} {z : Fin n → K}
    {D : Fin n → Derivation L K K} (hd : AuxNs1177 D z) (O : ValuationSubring K)
    (aux_sym_9857 : ∀ a, ∀ w ∈ O, D a w ∈ O) {π : K} (hπ : AuxNs5700 O π) (i : Fin n)
    (hz : O.valuation (z i) < 1) : AuxNs5700 O (z i) := by
  have hD1 : D i (z i) = 1 := by rw [hd.1]; simp
  have h_step_18726 : z i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hD1
    exact zero_ne_one hD1
  have hle : O.valuation (z i) ≤ O.valuation π := (hπ.2 _).1 hz
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have aux_sym_5293 := hπ.1
    obtain ⟨h, h_step_20032⟩ : ∃ h, z i = π * h := ⟨z i / π, by field_simp⟩
    have hh : O.valuation h < 1 := by
      refine lt_of_not_ge fun hc => ?_
      have : O.valuation π ≤ O.valuation (z i) := by
        rw [h_step_20032, map_mul]
        exact le_mul_of_one_le_right' hc
      exact absurd hlt (not_lt.2 this)
    have h_step_13317 := hπ.aux_lem_166
    have hmem : ∀ w, O.valuation w < 1 → w ∈ O := fun w hw => (O.valuation_le_one_iff _).1 hw.le
    have hsum : O.valuation (π • D i h + h • D i π) < 1 := by
      refine O.valuation.map_add_lt ?_ ?_
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (aux_sym_9857 i h (hmem h hh)))).trans_lt h_step_13317
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (aux_sym_9857 i π (hmem π h_step_13317)))).trans_lt hh
    rw [← Derivation.leibniz, ← h_step_20032, hD1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨h_step_18726, fun a => by rw [heq]; exact hπ.2 a⟩

theorem i_sup_eq_of_ennreal_nnreal_lem {ι : Type} [Finite ι] (C : ι → Prop) (f : ι → ℝ≥0∞)
    (h : 1 < ⨆ (j) (_ : C j), f j) : ∃ j, C j ∧ f j = ⨆ (j) (_ : C j), f j := by
  obtain ⟨aux_sym_3336, -⟩ := lt_iSup_iff.1 h
  have : Nonempty ι := ⟨aux_sym_3336⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⨆ (_ : C j), f j)
  by_cases hc : C j
  · exact ⟨j, hc, by rw [← hj, iSup_pos hc]⟩
  · rw [← hj, iSup_neg hc] at h
    exact absurd h not_lt_bot

end h_step_53810

theorem aux_lem_9233 : auxDef_1500 := by
  intro hD L K _ _ _ _ X Δ n b q z ι D O hA hd hO hsub aux_sym_9857
  obtain ⟨-, π, hπ, -⟩ := hD L K X O hO
  unfold aux_sym_5167.AuxNs4562.ennrealNnrealISupDef
  by_cases h1 : (⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
      ∀ l, O.valuation (aux_sym_4716 Δ b j l) < 1), (Δ.level : ENNReal) / Δ.weight j) ≤ 1
  · exact Or.inl (sup_eq_left.2 h1)
  obtain ⟨j, hC, h_step_17731⟩ := i_sup_eq_of_ennreal_nnreal_lem _ _ (not_le.1 h1)
  obtain ⟨i, hi, hzi⟩ := lt_of_option_lem Δ hA O hsub j hC
  exact Or.inr ⟨j, i, hi, of_derivation_lem_268 hd O aux_sym_9857 hπ i hzi,
    by rw [sup_eq_right.2 (not_le.1 h1).le, h_step_17731]⟩

end aux_sym_5167.AuxNs4562
