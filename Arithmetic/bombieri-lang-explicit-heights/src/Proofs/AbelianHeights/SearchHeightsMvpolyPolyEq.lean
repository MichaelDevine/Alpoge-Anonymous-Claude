import Proofs.MatrixLinear.PolynomialRingsNs754CoreArithmeticExists

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial NumberField Module Height AbcStatement V.SchemeSetting V.EffectiveForm

namespace PolynomialRingsNs754

theorem mvpoly_poly_eq_lem_1990 (hL : IsMvpolyPolyDerivIffPred) {R : Type} [CommRing R] (p : SearchProcedure) (z : ℕ → R) :
    p.val z = aeval z (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem log_height_finrank_log_le_lem_20 {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
    (y' : Fin (M + 1) → F) (h0 : y' 0 = 1) (h : ∀ k, y k = 0 ∨ ∃ j, y k = y' j) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := by
  have h1 : ∀ k, ∃ o : Fin (M + 1) ⊕ Fin 1, y k = Sum.elim y' (0 : Fin 1 → F) o := fun k =>
    (h k).elim (fun e => ⟨.inr 0, by simp [e]⟩) fun ⟨j, e⟩ => ⟨.inl j, by simp [e]⟩
  choose φ hφ using h1
  have e : (Fin.cons 1 y : Fin (N + 1) → F) =
      Sum.elim y' (0 : Fin 1 → F) ∘ (Fin.cons (Sum.inl 0) φ : Fin (N + 1) → Fin (M + 1) ⊕ Fin 1) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [h0]
    · simp [hφ]
  rw [e]
  exact (logHeight_comp_le _ _).trans (logHeight_sumElim_zero_eq y').le

end PolynomialRingsNs754

open PolynomialRingsNs754 in
theorem abelian_heights_le_lem_166 : PolynomialRingsNs754 := by
  intro hL hB hC h_step_hyp_57816 h_step_hyp_40508
  refine ⟨IsCardLePred44, polynomial_rings_eq_lem_992.to_comp, fun G hG N T c η x s hT hg core_arithmetic_eq_lem_15176 hbelow hs => ?_⟩
  have log_height_finrank_log_le_lem_8 : IsCardLePred44 (T, c) ≤ s := hs
  simp only [IsCardLePred44] at log_height_finrank_log_le_lem_8
  have hlen := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176
  by_cases hD : c.1.val (IsCoreArithmeticExistsPred22 T x) = 0
  · exact Or.inl (polynomial_rings_prop_lem_726 hC hB core_arithmetic_eq_lem_15176 (by omega) hD)
  by_cases hR : PolynomialRingsNs958 (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := h_step_hyp_40508 (polynomialRingsDef_528 c N T η) T.length (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT) (polynomial_rings_eq_lem_6376 core_arithmetic_eq_lem_15176 hT hL hg)
  choose T' hT' using core_arithmetic_exists_lem_418 core_arithmetic_eq_lem_15176 hT δ hg
  intro F _ _ i y hy
  let coreArithmeticDef_2886 : ℕ → ℂ := computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T η)) (IsCoreArithmeticExistsPred22 (List.range N) η)
  let IsMatrixLinearExistsPred640 : ℕ → F := computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T (IsPolynomialRingsLtPred96 y))) (IsPolynomialRingsLtPred96 y)
  have matrix_linear_mem_lem_1702 := polynomial_rings_eq_of_mvpoly_poly_lem_126 core_arithmetic_eq_lem_15176 hT hbelow hD i hy
  let y' : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1) → F := fun j => (c.2.1.getD j []).val IsMatrixLinearExistsPred640
  have h_step_hyp_46074 : ∀ j, aeval coreArithmeticDef_2886 (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.artinGaloisDef_50 N T η j := fun j =>
    (mvpoly_poly_eq_lem_1990 hL _ coreArithmeticDef_2886).symm
  have hy' : ∀ j : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1), aeval IsMatrixLinearExistsPred640 (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (mvpoly_poly_eq_lem_1990 hL _ IsMatrixLinearExistsPred640).symm
  have hX : ∀ k < N, aeval coreArithmeticDef_2886 (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [coreArithmeticDef_2886, polynomial_rings_lt_lem_208, hk]
  have h_eq_hyp_9686 : ∀ k (hk : k < N), aeval IsMatrixLinearExistsPred640 (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [IsMatrixLinearExistsPred640, IsPolynomialRingsLtPred96, hk]
  have hQs : ∀ b : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (polynomial_rings_le_lem_1522 _ [] size rfl b).trans (by omega)
  have formHeight : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    polynomial_rings_le_lem_1522 _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have h_le_hyp_15198 := hG s (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ) T' c.2.2.2.1 (fun k => polynomialRingsDef_1020 c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert polynomial_rings_eq_lem_734 core_arithmetic_eq_lem_15176 hT hg using 1; funext l; exact hT' l)
    (fun b => matrix_linear_prop_lem_2586 core_arithmetic_eq_lem_15176 hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => mvpoly_poly_eq_lem_34 hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => matrix_linear_prop_lem_162 core_arithmetic_eq_lem_15176 hT δ hδ T' hT' hC hB hg k (by have := formHeight k; omega)
      (by have := formHeight k; omega))
    ⟨0, rfl⟩
    (fun k => polynomial_rings_prop_lem_1836 core_arithmetic_eq_lem_15176 hT δ hδ hL h_step_hyp_57816 k.2)
    (by simpa [Fin.val_succ] using polynomial_rings_eq_lem_896 core_arithmetic_eq_lem_15176 hT hL hg)
    F y' ?_
  · rcases h_le_hyp_15198 with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := matrix_linear_mem_lem_1702 (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [h_step_hyp_46074, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', h_eq_hyp_9686 _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, h_ne_zero_hyp_280, hb, h0⟩ := polynomial_rings_prop_lem_44 i (y' ∘ T') hu hE
      exact ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := matrix_linear_mem_lem_1702 (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [h_step_hyp_46074, map_one]; exact core_arithmetic_eq_lem_15176.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases core_arithmetic_eq_lem_15176.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := matrix_linear_mem_lem_1702 (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, h_eq_hyp_9686 _ k.2] at e
          exact e
        · right
          have hj' : j < (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := matrix_linear_mem_lem_1702 (X (k + 1)) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, h_step_hyp_46074]; exact h)
          rw [h_eq_hyp_9686 _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := log_height_finrank_log_le_lem_20 y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval coreArithmeticDef_2886 (aeval (fun j : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1) =>
        SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1288]
      simp only [h_step_hyp_46074]
      have h4 := congrArg (IsCoreArithmeticEqPred10 c N T η) hf
      rw [map_zero, polynomial_rings_eq_of_mvpoly_poly_lem_440] at h4
      exact h4
    have h2 := transfer core_arithmetic_eq_lem_15176 hT hbelow hD i hy _ h1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1288] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end Arithmetic2.SearchHeights

