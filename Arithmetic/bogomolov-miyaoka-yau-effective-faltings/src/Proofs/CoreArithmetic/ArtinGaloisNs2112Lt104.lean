import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

section h_step_hyp_60812

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem val_lt_lem_104 {R : Set K} (O : ValuationSubring K)
    (hR : R ⊆ (O : Set K)) {ι : Type} [Fintype ι] {z : ι → K} (hz : ∀ l, O.valuation (z l) < 1)
    {w : K} (hw : w ∈ submodule_abs_le_of_matrix_lem R z) : O.valuation w < 1 := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hR (hc l)))).trans_lt (hz l)

theorem val_exists_of_prime_lem {X : ArtinGaloisNs80 L K} (Δ : PolynomialRingsNs1372 X) {n : ℕ}
    {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {z : Fin n → K}
    {ι : Fin Δ.count → Option (Fin n)} (hA : PolynomialRingsNs1616 Δ b q z ι) (O : ValuationSubring K)
    (hO : X.localRing b q ⊆ (O : Set K)) (j : Fin Δ.count)
    (hj : ∃ b', (∀ i, X.x i / X.x b' ∈ O) ∧ ∀ l, O.valuation (mvpolyPolyDef_636 Δ b' j l) < 1) :
    ∃ i, ι j = some i ∧ O.valuation (z i) < 1 := by
  obtain ⟨b', -, hb'⟩ := hj
  have heq : ∀ l, O.valuation (mvpolyPolyDef_636 Δ b j l) < 1 := by
    intro l
    have hr : X.x b' / X.x b ∈ O := hO (ideal_prime_mem_lem_18 q (polynomial_rings_mem_lem_478 X b b'))
    have h : mvpolyPolyDef_636 Δ b j l = mvpolyPolyDef_636 Δ b' j l * (X.x b' / X.x b) ^ Δ.deg j := by
      have polynomial_rings_eq_lem_496 := X.x_ne b
      have h_ne_zero_hyp_44 := X.x_ne b'
      unfold mvpolyPolyDef_636
      rw [div_pow, div_mul_div_comm, mul_comm (X.x b' ^ _) (X.x b ^ _),
        mul_div_mul_right _ _ (pow_ne_zero _ h_ne_zero_hyp_44)]
    rw [h, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hb' l)
    rw [map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff _).2 hr) _
  have key : ∀ w, w ∈ submodule_abs_le_of_matrix_lem (X.localRing b q) ![(ι j).elim 1 z] → O.valuation w < 1 :=
    fun w hw => val_lt_lem_104 O hO heq (by rw [hA.ideal j]; exact hw)
  cases hi : ι j with
  | none =>
    have h1 := key 1 (by rw [hi]; simpa using artin_galois_mem_of_prime_lem_42 q ![(1 : K)] 0)
    simp at h1
  | some i =>
    exact ⟨i, rfl, key (z i) (by rw [hi]; simpa using artin_galois_mem_of_prime_lem_42 q ![z i] 0)⟩

theorem core_arithmetic_prop_of_val_lem_6 {n : ℕ} {z : Fin n → K}
    {D : Fin n → Derivation L K K} (hd : TorusFourierNs6 D z) (O : ValuationSubring K)
    (prop_fld_2140 : ∀ a, ∀ w ∈ O, D a w ∈ O) {π : K} (hπ : ArtinGaloisNs2620 O π) (i : Fin n)
    (hz : O.valuation (z i) < 1) : ArtinGaloisNs2620 O (z i) := by
  have hD1 : D i (z i) = 1 := by rw [hd.1]; simp
  have h_step_hyp_21172 : z i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hD1
    exact zero_ne_one hD1
  have hle : O.valuation (z i) ≤ O.valuation π := (hπ.2 _).1 hz
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have nat_deg_lt_fld_2 := hπ.1
    obtain ⟨h, h_step_hyp_22656⟩ : ∃ h, z i = π * h := ⟨z i / π, by field_simp⟩
    have hh : O.valuation h < 1 := by
      refine lt_of_not_ge fun hc => ?_
      have : O.valuation π ≤ O.valuation (z i) := by
        rw [h_step_hyp_22656, map_mul]
        exact le_mul_of_one_le_right' hc
      exact absurd hlt (not_lt.2 this)
    have h_step_hyp_15080 := hπ.val_lt_of_irred_lem
    have hmem : ∀ w, O.valuation w < 1 → w ∈ O := fun w hw => (O.valuation_le_one_iff _).1 hw.le
    have hsum : O.valuation (π • D i h + h • D i π) < 1 := by
      refine O.valuation.map_add_lt ?_ ?_
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (prop_fld_2140 i h (hmem h hh)))).trans_lt h_step_hyp_15080
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (prop_fld_2140 i π (hmem π h_step_hyp_15080)))).trans_lt hh
    rw [← Derivation.leibniz, ← h_step_hyp_22656, hD1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨h_step_hyp_21172, fun a => by rw [heq]; exact hπ.2 a⟩

theorem core_arithmetic_exists_lem_900 {ι : Type} [Finite ι] (C : ι → Prop) (f : ι → ℝ≥0∞)
    (h : 1 < ⨆ (j) (_ : C j), f j) : ∃ j, C j ∧ f j = ⨆ (j) (_ : C j), f j := by
  obtain ⟨ideal_zmod_eventually_lem, -⟩ := lt_iSup_iff.1 h
  have : Nonempty ι := ⟨ideal_zmod_eventually_lem⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⨆ (_ : C j), f j)
  by_cases hc : C j
  · exact ⟨j, hc, by rw [← hj, iSup_pos hc]⟩
  · rw [← hj, iSup_neg hc] at h
    exact absurd h not_lt_bot

end h_step_hyp_60812

theorem core_arithmetic_eq_lem_7194 : IsArtinGaloisEqPred200 := by
  intro hD L K _ _ _ _ X Δ n b q z ι D O hA hd hO hsub prop_fld_2140
  obtain ⟨-, π, hπ, -⟩ := hD L K X O hO
  unfold Arithmetic2.ArtinGaloisNs2112.IsValExistsPred4
  by_cases h1 : (⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
      ∀ l, O.valuation (mvpolyPolyDef_636 Δ b j l) < 1), (Δ.level : ENNReal) / Δ.weight j) ≤ 1
  · exact Or.inl (sup_eq_left.2 h1)
  obtain ⟨j, hC, h_step_hyp_20038⟩ := core_arithmetic_exists_lem_900 _ _ (not_le.1 h1)
  obtain ⟨i, hi, hzi⟩ := val_exists_of_prime_lem Δ hA O hsub j hC
  exact Or.inr ⟨j, i, hi, core_arithmetic_prop_of_val_lem_6 hd O prop_fld_2140 hπ i hzi,
    by rw [sup_eq_right.2 (not_le.1 h1).le, h_step_hyp_20038]⟩

end Arithmetic2.ArtinGaloisNs2112
