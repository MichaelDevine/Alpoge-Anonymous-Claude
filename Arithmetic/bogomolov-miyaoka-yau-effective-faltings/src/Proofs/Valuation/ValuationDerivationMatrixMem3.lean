import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs557

open aux_sym_5167.V.aux_sym_956

variable {K : Type} [Field K]

theorem det_lem_55 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem aux_lt_lem_1337 (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem finset_prod_mem_of_derivation_lem (h_step_47409 : AuxNs137) (h_step_50312 : derivationSumDef_17) (h_step_36516 : derivationDef_60) (h_step_11635 : aux_sym_5890)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → derivationComplexDef_6 p') (aux_sym_6778 : HasTrdeg2 ℂ K (p + 1))
    (aux_sym_5417 : AuxNs4408 (aux_sym_198 ℂ c y)) (X : AuxNs400 ℂ K) (O : ValuationSubring K)
    (hO : AuxNs4105 X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : AuxNs1177 D z) (h_step_27609 : ∀ l, z l ∈ O) (aux_sym_9857 : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    aux_decl_205 D c y ∈ O ∧ ∀ l, derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := h_step_47409 ℂ K X O hO
  by_cases aux_sym_3246 : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT aux_sym_3246
    have hcons : ∀ r : K, r ∈ O → ∀ a, aux_sym_14 D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold aux_sym_14
      refine det_lem_55 O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine aux_sym_9857 k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => h_step_27609 i)⟩
    · unfold aux_decl_205; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold derivationSumDef_15; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (h_step_27609 l) a)
  push Not at aux_sym_3246
  obtain ⟨i, hi⟩ := aux_sym_3246
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (h_step_27609 i)) hi
  have h_step_44711 : D i (z i) = 1 := by simpa using hD.1 i i
  have aux_sym_5293 : π ≠ 0 := hπ.1.1
  have aux_sym_10996 : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have h_step_34414 : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr aux_sym_5293))]
      exact hlt
    have h_step_18087 : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ aux_sym_5293]
    have h_step_13577 : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (aux_lt_lem_1337 O h_step_34414 (aux_sym_9857 i _ h_step_18087))
        (aux_lt_lem_1337 O hvw (aux_sym_9857 i _ aux_sym_10996))
    rw [h_step_44711, map_one] at h_step_13577
    exact lt_irrefl _ h_step_13577
  have hdisc : auxDef_131 O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at h_step_44711, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := h_step_36516 ℂ K p t O D z c y i hD aux_sym_9857 hdisc (aux_sym_5417 O hconst)
  have aux_sym_8200 : ∀ l, derivationSumDef_15 D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => h_step_27609 k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (derivationSumDef_15 D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => h_step_27609 k)
  refine ⟨?_, aux_sym_8200⟩
  obtain _ | p' := p
  · rw [← h_step_50312 ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => aux_sym_9857 l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact h_step_11635 K X p' t O D z c y i (hclosed p' rfl) aux_sym_6778 hO hD h_step_27609 aux_sym_9857 hdisc.1 aux_sym_5417

end AuxNs557

theorem AuxNs557 : auxDef_13717 := by
  intro h_step_46071 h_step_47409 h_step_47720 h_step_13557 h_step_50312 h_step_36516 h_step_11635 K _ _ p t c y hclosed aux_sym_3024 aux_sym_6778 aux_sym_5417
  classical
  obtain ⟨X, hX, hXm⟩ := h_step_46071 ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun aux_sym_5436 : Fin t × Fin p => y aux_sym_5436.1 aux_sym_5436.2) aux_sym_3024 aux_sym_6778
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, h_step_24935, hT⟩ := hXm b q hq
  obtain ⟨D, hD, h_step_13365⟩ := (h_step_13557 ℂ K (p + 1) z).2 X b q aux_sym_6778 h_step_24935
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.aux_sym_7565 b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.aux_sym_5398 b r →
      aux_decl_205 D c y ∈ O ∧ ∀ l, derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr h_step_31364
    have hsub : X.aux_sym_5398 b q ⊆ O := by rw [h_step_31364]; exact aux_subset_lem_173 hr
    refine AuxNs557.finset_prod_mem_of_derivation_lem h_step_47409 h_step_50312 h_step_36516 h_step_11635 c y hclosed aux_sym_6778 aux_sym_5417 X O
      ⟨hO, b, r, h_step_31364⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [h_step_31364] at hw'
      have h2 := h_step_13365 r hr a w hw'
      rw [← h_step_31364] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, h_step_13365 q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact h_step_47720 ℂ K X (p + 1) b q _ aux_sym_6778 hX fun O r hO hr h_step_31364 => (key O r hO hr h_step_31364).1
  · exact h_step_47720 ℂ K X (p + 1) b q _ aux_sym_6778 hX fun O r hO hr h_step_31364 => (key O r hO hr h_step_31364).2 l

end aux_sym_5167.AuxNs4944
