import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearNs174

open Arithmetic2.V.SchemeSetting

variable {K : Type} [Field K]

theorem det_card_mem_of_submodule_matrix_lem {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem val_lt_lem_310 (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem matrix_linear_prop_of_val_lem_14 (h_step_hyp_53560 : ArtinGaloisCoreNs) (h_step_hyp_56834 : SumStruct164) (h_step_hyp_41366 : PolynomialRingsStruct194) (h_step_hyp_13192 : CoreArithmeticNs2216)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → PolynomialRingsStruct252 p') (matrix_linear_mem_lem_1702 : HasTrdeg ℂ K (p + 1))
    (diff_on_diff_exists_lem_8 : CoreArithmeticNs2582 (sum_eq_lem_32 ℂ c y)) (X : ArtinGaloisNs80 ℂ K) (O : ValuationSubring K)
    (hO : PolynomialRingsTransportNs2 X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : TorusFourierNs6 D z) (h_mem_hyp_2126 : ∀ l, z l ∈ O) (prop_fld_2140 : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    combinatorics_graph_lt_lem_2 D c y ∈ O ∧ ∀ l, sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := h_step_hyp_53560 ℂ K X O hO
  by_cases core_arithmetic_eq_lem_7230 : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT core_arithmetic_eq_lem_7230
    have hcons : ∀ r : K, r ∈ O → ∀ a, mvpolyPolyMvpolyDef D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold mvpolyPolyMvpolyDef
      refine det_card_mem_of_submodule_matrix_lem O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine prop_fld_2140 k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => h_mem_hyp_2126 i)⟩
    · unfold combinatorics_graph_lt_lem_2; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold sumDef_586; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (h_mem_hyp_2126 l) a)
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨i, hi⟩ := core_arithmetic_eq_lem_7230
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (h_mem_hyp_2126 i)) hi
  have h_le_hyp_12454 : D i (z i) = 1 := by simpa using hD.1 i i
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.1.1
  have val_fld_6744 : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have h_lt_hyp_1410 : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2))]
      exact hlt
    have h_ideal_mem_hyp_32 : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ nat_deg_lt_fld_2]
    have h_lt_hyp_516 : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (val_lt_lem_310 O h_lt_hyp_1410 (prop_fld_2140 i _ h_ideal_mem_hyp_32))
        (val_lt_lem_310 O hvw (prop_fld_2140 i _ val_fld_6744))
    rw [h_le_hyp_12454, map_one] at h_lt_hyp_516
    exact lt_irrefl _ h_lt_hyp_516
  have hdisc : IsValExistsPred2 O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at h_le_hyp_12454, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := h_step_hyp_41366 ℂ K p t O D z c y i hD prop_fld_2140 hdisc (diff_on_diff_exists_lem_8 O hconst)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ l, sumDef_586 D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => h_mem_hyp_2126 k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (sumDef_586 D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => h_mem_hyp_2126 k)
  refine ⟨?_, mvpoly_poly_tot_deg_le_lem_206⟩
  obtain _ | p' := p
  · rw [← h_step_hyp_56834 ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => prop_fld_2140 l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact h_step_hyp_13192 K X p' t O D z c y i (hclosed p' rfl) matrix_linear_mem_lem_1702 hO hD h_mem_hyp_2126 prop_fld_2140 hdisc.1 diff_on_diff_exists_lem_8

end MatrixLinearNs174

theorem MatrixLinearNs174 : IsWittSubspaceEqPred1540 := by
  intro h_step_hyp_52026 h_step_hyp_53560 h_step_hyp_53914 h_step_hyp_15350 h_step_hyp_56834 h_step_hyp_41366 h_step_hyp_13192 K _ _ p t c y hclosed absDef_164 matrix_linear_mem_lem_1702 diff_on_diff_exists_lem_8
  classical
  obtain ⟨X, hX, hXm⟩ := h_step_hyp_52026 ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun polynomial_rings_eq_lem_3548 : Fin t × Fin p => y polynomial_rings_eq_lem_3548.1 polynomial_rings_eq_lem_3548.2) absDef_164 matrix_linear_mem_lem_1702
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, h_norm_lt_hyp_44, hT⟩ := hXm b q hq
  obtain ⟨D, hD, h_step_hyp_15138⟩ := (h_step_hyp_15350 ℂ K (p + 1) z).2 X b q matrix_linear_mem_lem_1702 h_norm_lt_hyp_44
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.localRing b r →
      combinatorics_graph_lt_lem_2 D c y ∈ O ∧ ∀ l, sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr h_step_hyp_35576
    have hsub : X.localRing b q ⊆ O := by rw [h_step_hyp_35576]; exact prime_subset_lem_6 hr
    refine MatrixLinearNs174.matrix_linear_prop_of_val_lem_14 h_step_hyp_53560 h_step_hyp_56834 h_step_hyp_41366 h_step_hyp_13192 c y hclosed matrix_linear_mem_lem_1702 diff_on_diff_exists_lem_8 X O
      ⟨hO, b, r, h_step_hyp_35576⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [h_step_hyp_35576] at hw'
      have h2 := h_step_hyp_15138 r hr a w hw'
      rw [← h_step_hyp_35576] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, h_step_hyp_15138 q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact h_step_hyp_53914 ℂ K X (p + 1) b q _ matrix_linear_mem_lem_1702 hX fun O r hO hr h_step_hyp_35576 => (key O r hO hr h_step_hyp_35576).1
  · exact h_step_hyp_53914 ℂ K X (p + 1) b q _ matrix_linear_mem_lem_1702 hX fun O r hO hr h_step_hyp_35576 => (key O r hO hr h_step_hyp_35576).2 l

end Arithmetic2.PolynomialRingsNs1682
