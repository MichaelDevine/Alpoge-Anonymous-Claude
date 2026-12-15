module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem ideal_ne_zero_of_mvpoly_poly_lem (hC : IsIdealExistsPred58) (n : ℕ) (ρ : List PolynomialRingsNs810) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (core_arithmetic_eq_lem_11594 : List PolynomialRingsNs810),
      Ideal.ofList ((ρ ++ core_arithmetic_eq_lem_11594).map (PolynomialRingsNs810.mvpolyPolyProdDef n)) = J →
      ∃ l : List PolynomialRingsNs964,
        (∀ t < l.length, (l.getD t default).check n ρ
          (core_arithmetic_eq_lem_11594 ++ (l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ core_arithmetic_eq_lem_11594 ++ l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)).map (PolynomialRingsNs810.mvpolyPolyProdDef n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro core_arithmetic_eq_lem_11594 matrix_eq_zero_lem_168
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ core_arithmetic_eq_lem_11594).map (PolynomialRingsNs810.mvpolyPolyProdDef n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ core_arithmetic_eq_lem_11594 fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (core_arithmetic_eq_lem_11594 ++ [s.polynomialRingsDef_624 n])).map (PolynomialRingsNs810.mvpolyPolyProdDef n)) := by
      rw [← matrix_eq_zero_lem_168]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (core_arithmetic_eq_lem_11594 ++ [s.polynomialRingsDef_624 n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem polynomial_rings_eq_lem_3472 : IsArtinGaloisEqPred126 := by
  intro hS hN hC n ρ
  obtain ⟨matrix_linear_le_lem_250, -, -, -, hconst, -, -, -, -, hsum, h_step_hyp_41222, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := ideal_ne_zero_of_mvpoly_poly_lem hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)) (C c) hmem
  have h_eq_hyp_296 : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have h_eq_hyp_3682 : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)) := by
    rw [← List.zip_append h_eq_hyp_296, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : PolynomialRingsNs810.polynomialRingsDef_572 n (PolynomialRingsNs810.add (PolynomialRingsNs810.polynomialRingsDef_58 ((cs.take ρ.length).zip ρ))
      (PolynomialRingsNs810.polynomialRingsDef_58 ((cs.drop ρ.length).zip (l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)))))
      (PolynomialRingsNs810.const c) = true := by
    rw [h_step_hyp_41222, matrix_linear_le_lem_250, hsum, hsum, hconst]
    exact hcs
  have core_arithmetic_eq_lem_7230 : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (PolynomialRingsNs964.polynomialRingsDef_624 n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [polynomialRingsDef_890, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, h_eq_hyp_296⟩, h_eq_hyp_3682⟩, heq⟩, core_arithmetic_eq_lem_7230⟩

end Arithmetic2.AbelianHeights
