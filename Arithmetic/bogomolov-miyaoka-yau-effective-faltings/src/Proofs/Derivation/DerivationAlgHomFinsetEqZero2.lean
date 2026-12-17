import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationAlgHomNs5

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_lem_1295 (hR : algHomDef_197) (X : Frame k F) (P : aux_sym_9762 k F) : X.aux_sym_81 P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem of_derivation_finset_lem_7 (hP : auxDef_7035) {a : Derivation ℤ F F} {D : Finset (aux_sym_9762 k F)} {N : ℕ}
    (h : AuxNs1001 a D (fun P => P.aux_sym_350) N) (y : aux_sym_9762 k F) :
    AuxNs1001 a (insert y D) (fun P => P.aux_sym_350) (N + 1) := by
  refine ⟨fun P h_step_32314 => ⟨P.aux_eq_lem_12895 hP, ?_⟩, fun P h_step_32314 => h.2 P fun hm => h_step_32314 (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.aux_lem_27824 (by push_cast; omega) (h.1 P hD).2
  · exact P.aux_lem_27824 (by push_cast; omega) (h.2 P hD)

end DerivationAlgHomNs5

theorem aux_lem_21974 : auxDef_3193 := by
  intro hL h_step_26759 h_step_34763 h_step_12883 h_step_5812 k F _ _ _ _ X d a y c hlift aux_sym_1427
  obtain ⟨⟨D, N, h_step_53167⟩, -⟩ := h_step_12883 k F X d a hlift
  have h_step_36498 := hL.fld_1474
  have hM := hL.aux_sym_7194
  have hA := hL.aux_sym_3120
  have hDz : ∀ P : aux_sym_9762 k F, X.D P.aux_sym_350 ≠ 0 ∧ X.K P = -(P.aux_sym_61 (X.D P.aux_sym_350)) := fun P =>
    X.aux_ne_zero_lem_1183 hL.fld_124 hL.aux_sym_4124 hL.fld_949 hL.fld_1197 P (P.aux_eq_lem_12895 h_step_36498)
  have h_step_32314 := DerivationAlgHomNs5.of_derivation_finset_lem_7 h_step_36498 h_step_53167 y
  let u : aux_sym_9762 k F → F := fun P => if P = y then algebraMap k F c * P.aux_sym_350⁻¹ else 0
  let h : aux_sym_9762 k F → F := fun P => (u P - a P.aux_sym_350) / X.D P.aux_sym_350
  have h_step_35907 := (hL.aux_sym_982 k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have aux_sym_5010 : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.aux_sym_81 P (h P * q) =
        X.aux_sym_81 P (u P * q / X.D P.aux_sym_350) - X.aux_sym_81 P (q * a P.aux_sym_350 / X.D P.aux_sym_350) := by
      intro P
      have e : h P * q = u P * q / X.D P.aux_sym_350 + algebraMap k F (-1) * (q * a P.aux_sym_350 / X.D P.aux_sym_350) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.fld_2548 k F X P _ _ 0).1, (hL.fld_2548 k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.aux_sym_81 P (u P * q / X.D P.aux_sym_350) = c * aux_decl_138 X 2 y.aux_sym_350 y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.aux_sym_350⁻¹ * q / X.D y.aux_sym_350 =
            algebraMap k F c * (y.aux_sym_350⁻¹ * q / X.D y.aux_sym_350) by ring,
          (hL.fld_2548 k F X y _ 0 c).2]
        congr 1
        unfold Frame.aux_sym_81 aux_decl_138
        rw [show y.aux_sym_350⁻¹ * q / X.D y.aux_sym_350 / X.D y.aux_sym_350 =
            y.aux_sym_350 ^ (-1 : ℤ) * (q / X.D y.aux_sym_350 ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (h_step_26759 k F X y y.aux_sym_350 (y.aux_eq_lem_12895 h_step_36498)).2.2.1]
        norm_num
      · intro P _ h_step_33559
        simp only [u, h_step_33559, ↓reduceIte, zero_mul, zero_div]
        exact DerivationAlgHomNs5.aux_lem_1295 hL.fld_2548 X P
    have h2 : ∑ P ∈ insert y D, X.aux_sym_81 P (q * a P.aux_sym_350 / X.D P.aux_sym_350) = aux_sym_1211 X a q := by
      rw [h_step_5812 k F X d a (insert y D) (fun P => P.aux_sym_350) (N + 1) hlift h_step_32314 q aux_sym_5010]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.aux_sym_81
      congr 1
      ring
    rw [h1, h2, aux_sym_1427 q aux_sym_5010, sub_self]
  obtain ⟨f, aux_sym_3593, hfN⟩ := h_step_35907
  have aux_sym_3246 : ∀ P : aux_sym_9762 k F, P.aux_decl_218 0 (a P.aux_sym_350 + f * X.D P.aux_sym_350 - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.aux_decl_218 (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using aux_sym_3593 P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have h_step_33559 : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.aux_decl_218 0 (a P.aux_sym_350) := h_step_53167.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.aux_decl_218 (X.K P) (X.D P.aux_sym_350)⁻¹ := Or.inr (by rw [P.aux_eq_lem_15486 hM hD0, hK])
        have hh : P.aux_decl_218 (X.K P) (h P) := by
          have e : h P = -a P.aux_sym_350 * (X.D P.aux_sym_350)⁻¹ := by
            simp only [h, u, h_step_33559, ↓reduceIte]
            ring
          rw [e]
          simpa using P.aux_sym_1014 hM (P.aux_sym_7075 hM ha) hi
        exact P.aux_sym_3675 hM hA hf hh
    have e : a P.aux_sym_350 + f * X.D P.aux_sym_350 - u P = (f - h P) * X.D P.aux_sym_350 := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.aux_sym_1014 hM hfh (show P.aux_decl_218 (P.aux_sym_61 (X.D P.aux_sym_350)) (X.D P.aux_sym_350) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have aux_sym_6589 := ((h_step_34763 k F X).2.1 f)
  refine ⟨a + aux_sym_31 X f, fun c' => ?_, ?_, fun P h_step_33559 => ?_⟩
  · rw [Derivation.add_apply, hlift c', aux_sym_6589.1 c']
    simp
  · have e : (a + aux_sym_31 X f) y.aux_sym_350 - c • y.aux_sym_350⁻¹ = a y.aux_sym_350 + f * X.D y.aux_sym_350 - u y := by
      rw [Derivation.add_apply, aux_sym_6589.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact aux_sym_3246 y
  · have e : (a + aux_sym_31 X f) P.aux_sym_350 = a P.aux_sym_350 + f * X.D P.aux_sym_350 - u P := by
      rw [Derivation.add_apply, aux_sym_6589.2]
      simp [u, h_step_33559]
    rw [e]
    exact aux_sym_3246 P

end aux_sym_5167.AuxNs6291.AuxNs253
