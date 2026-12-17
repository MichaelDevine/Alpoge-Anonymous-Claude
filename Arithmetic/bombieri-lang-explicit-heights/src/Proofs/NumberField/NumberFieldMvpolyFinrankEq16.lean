import Proofs.Derivation.DerivationMvpolyPolyEq35

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial NumberField Module Height aux_sym_4157 V.aux_sym_956 V.aux_sym_7037

namespace AuxNs2384

theorem aeval_eq_lem_120 (hL : mvpolyCoeffMultisetDef) {R : Type} [CommRing R] (p : AuxNs44) (z : ℕ → R) :
    p.val z = aeval z (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem le_of_number_field_lem_73 {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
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

end AuxNs2384

open AuxNs2384 in
theorem aux_lem_4217 : AuxNs2384 := by
  intro hL hB hC h_step_51169 h_step_35767
  refine ⟨aux_decl_644, computable_lem_123.to_comp, fun G hG N T c η x s hT hg aux_sym_6589 hbelow hs => ?_⟩
  have aux_sym_2965 : aux_decl_644 (T, c) ≤ s := hs
  simp only [aux_decl_644] at aux_sym_2965
  have hlen := aux_sym_8964 aux_sym_6589
  by_cases hD : c.1.val (aux_sym_357 T x) = 0
  · exact Or.inl (aux_lem_11653 hC hB aux_sym_6589 (by omega) hD)
  by_cases hR : AuxNs2918 (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := h_step_35767 (aux_sym_4696 c N T η) T.length (aux_sym_10772 aux_sym_6589 hT) (aux_lem_28458 aux_sym_6589 hT hL hg)
  choose T' hT' using aux_lem_9988 aux_sym_6589 hT δ hg
  intro F _ _ i y hy
  let aux_sym_10798 : ℕ → ℂ := aux_decl_83 (1 / c.1.val (aux_sym_357 T η)) (aux_sym_357 (List.range N) η)
  let aux_sym_10777 : ℕ → F := aux_decl_83 (1 / c.1.val (aux_sym_357 T (aux_sym_5996 y))) (aux_sym_5996 y)
  have aux_sym_6778 := aeval_eq_of_mvpoly_list_lem aux_sym_6589 hT hbelow hD i hy
  let y' : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1) → F := fun j => (c.2.1.getD j []).val aux_sym_10777
  have h_step_40667 : ∀ j, aeval aux_sym_10798 (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.aux_sym_271 N T η j := fun j =>
    (aeval_eq_lem_120 hL _ aux_sym_10798).symm
  have hy' : ∀ j : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1), aeval aux_sym_10777 (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (aeval_eq_lem_120 hL _ aux_sym_10777).symm
  have hX : ∀ k < N, aeval aux_sym_10798 (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [aux_sym_10798, list_lem_14, hk]
  have h_step_55304 : ∀ k (hk : k < N), aeval aux_sym_10777 (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [aux_sym_10777, aux_sym_5996, hk]
  have hQs : ∀ b : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (sum_le_of_list_lem_16 _ [] size rfl b).trans (by omega)
  have aux_sym_9179 : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    sum_le_of_list_lem_16 _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have h_step_55255 := hG s (aux_sym_352 aux_sym_6589 δ) T' c.2.2.2.1 (fun k => auxDef_11454 c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert aux_lem_3507 aux_sym_6589 hT hg using 1; funext l; exact hT' l)
    (fun b => aux_lem_33378 aux_sym_6589 hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => aux_sym_413 hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => aux_lem_2248 aux_sym_6589 hT δ hδ T' hT' hC hB hg k (by have := aux_sym_9179 k; omega)
      (by have := aux_sym_9179 k; omega))
    ⟨0, rfl⟩
    (fun k => aux_lem_30508 aux_sym_6589 hT δ hδ hL h_step_51169 k.2)
    (by simpa [Fin.val_succ] using aux_lem_4279 aux_sym_6589 hT hL hg)
    F y' ?_
  · rcases h_step_55255 with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := aux_sym_6778 (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [h_step_40667, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', h_step_55304 _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, h_step_8519, hb, h0⟩ := of_ring_hom_complex_lem i (y' ∘ T') hu hE
      exact ⟨H, h_step_8519, aux_sym_6714 hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := aux_sym_6778 (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [h_step_40667, map_one]; exact aux_sym_6589.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases aux_sym_6589.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := aux_sym_6778 (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, h_step_55304 _ k.2] at e
          exact e
        · right
          have hj' : j < (aux_sym_352 aux_sym_6589 δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := aux_sym_6778 (X (k + 1)) (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, h_step_40667]; exact h)
          rw [h_step_55304 _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := le_of_number_field_lem_73 y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval aux_sym_10798 (aeval (fun j : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1) =>
        AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [aeval_eq_of_mvpoly_lem_232]
      simp only [h_step_40667]
      have h4 := congrArg (aux_sym_240 c N T η) hf
      rw [map_zero, aeval_eq_of_mvpoly_ring_hom_lem_11] at h4
      exact h4
    have h2 := transfer aux_sym_6589 hT hbelow hD i hy _ h1
    rw [aeval_eq_of_mvpoly_lem_232] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end aux_sym_5167.AuxNs5782

