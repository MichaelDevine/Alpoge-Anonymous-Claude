import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs554

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem artin_galois_iff_lem_542 (hM : ArtinGaloisStruct316) (P : Place k F) {a g : F} (hg : g ≠ 0) :
    P.suppSumProdDef 0 (a / g) ↔ P.suppSumProdDef (P.nat_deg_exists_lem g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.matrix_linear_le_lem_2294 _, fun _ => P.matrix_linear_le_lem_2294 _⟩
  · rw [P.matrix_linear_iff_lem_570 (div_ne_zero ha hg), P.matrix_linear_iff_lem_570 ha, P.sum_prod_ne_zero_lem_10 hM ha hg]
    constructor <;> intro h <;> linarith

end ArtinGaloisNs554

theorem ArtinGaloisNs554 : IsMatrixLinearEqPred432 := by
  intro k hR val_fld_2938 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h h_eq_hyp_3362 log_height_finrank_log_le_lem_8 hfin
  have cl := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_step_hyp_11146 := cl.val_eq_lem_308
  have h_step_hyp_57086 := cl.artinGaloisDef_482
  have convexMeasureDef_372 := k.artin_galois_prop_lem_12 ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := val_fld_2938 L Ω F t ht X b S M hM G hG
  obtain ⟨h_step_hyp_34736, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, artinGaloisDef_732 M G i ≠ 0 := g1.2.2.1
  have h_lt_hyp_1232 : ∀ i, 0 < artinGaloisDef_732 M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have h_sum_le_hyp_66 : ∀ (β : S.CoreArithmeticNs3758) j, (j = β.1 ∨ j = (S.matrix_linear_eq_lem_3368 β).1) → M.v j (G β) = artinGaloisDef_732 M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : Place Ω F, log_height_le_lem_26 M G x = -x.nat_deg_exists_lem (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (Place L (S.K i)) := fun i => by
    have := cl.val_fld_5518 L (S.K i)
    infer_instance
  let P0 : ∀ i, Place L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (artinGaloisDef_732 M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => h_lt_hyp_1232 i
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ := k.approx L Ω F b.1 (k.artin_galois_eq_lem_106 ht b) S.ι M.v hM.inj
    (fun i => convexMeasureDef_372.prop_fld_744 i) (fun i => h ⟨i, P0 i⟩) m hm0
  have h_ne_zero_hyp_494 : ∀ i, M.v i (linear_recurrence_eq_lem_96 - h ⟨i, P0 i⟩) ≤ artinGaloisDef_732 M G i := fun i =>
    (core_arithmetic_eq_zero_lem_46 i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (h β - linear_recurrence_eq_lem_96) ≤ artinGaloisDef_732 M G β.1 := by
    intro β
    have e : h β - linear_recurrence_eq_lem_96 = (h β - h ⟨β.1, P0 β.1⟩) - (linear_recurrence_eq_lem_96 - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (log_height_finrank_log_le_lem_8 β.1 β.2 (P0 β.1)) (h_ne_zero_hyp_494 β.1))
  have hB : ∀ (β : S.CoreArithmeticNs3758) j, (j = β.1 ∨ j = (S.matrix_linear_eq_lem_3368 β).1) →
      M.v j (h β - linear_recurrence_eq_lem_96) ≤ artinGaloisDef_732 M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (h_eq_hyp_3362 β).2.2
      have hpos : 0 < M.v (S.matrix_linear_eq_lem_3368 β).1 (G β) := by
        rw [h_sum_le_hyp_66 β _ (Or.inr rfl)]
        exact h_lt_hyp_1232 _
      rw [map_div₀, div_le_one hpos, h_sum_le_hyp_66 β _ (Or.inr rfl)] at h1
      have e : h β - linear_recurrence_eq_lem_96 = -(h (S.matrix_linear_eq_lem_3368 β) - h β) + (h (S.matrix_linear_eq_lem_3368 β) - linear_recurrence_eq_lem_96) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.matrix_linear_eq_lem_3368 β)))
      rw [Valuation.map_neg]
      exact h1
  have IsConvexMeasureExistsPred82 := hfin.union hG.fin
  obtain ⟨f1, h_step_hyp_60554, h_step_hyp_15282⟩ := (cl.core_arithmetic_eq_lem_1738 Ω F X (log_height_le_lem_26 M G) IsConvexMeasureExistsPred82.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have polynomial_rings_eq_lem_1442 : q = 0 := by
      have h' : q ∈ matrixDef_200 Ω ((1 : ℤ) • X.K + -log_height_le_lem_26 M G) := hq
      rw [one_smul, ← sub_eq_add_neg, h_step_hyp_34736] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst polynomial_rings_eq_lem_1442
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.val_fld_5768 Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have h_step_hyp_58940 : ∀ x : Place Ω F, x.suppSumProdDef (-(log_height_le_lem_26 M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ IsConvexMeasureExistsPred82.toFinset
    · exact h_step_hyp_60554 x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : log_height_le_lem_26 M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := h_step_hyp_15282 x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.matrix_linear_eq_lem_4472 h_step_hyp_11146 h_step_hyp_57086 h1 hx'.1
  have h_finrank_le_hyp_46 : ∀ ℓ ∈ matrixDef_200 Ω (log_height_le_lem_26 M G), ∀ x : Place Ω F, x.suppSumProdDef (-(log_height_le_lem_26 M G x)) ℓ :=
    fun ℓ hℓ => (cl.val_fld_2362 Ω F (log_height_le_lem_26 M G) ℓ).mp hℓ
  set E := matrixDef_200 Ω (log_height_le_lem_26 M G) with hE
  set g := f1 - linear_recurrence_eq_lem_96 with hg
  have : FiniteDimensional Ω E := cl.val_fld_3990 Ω F (log_height_le_lem_26 M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have h_mem_hyp_906 : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have h_step_hyp_31524 := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, h_step_hyp_192, h_le_hyp_120, h_eq_hyp_8526⟩ := ((k.val_fld_1726.norm Ω F (F ⧸ E) b.1).prop_fld_1910 (artinGaloisDef_1494 M G) E.mkQ W
    h_step_hyp_31524).2 (E.mkQ g) (Submodule.mem_map_of_mem h_mem_hyp_906)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ ℓ ∈ E, artinGaloisDef_1494 M G v ≤ artinGaloisDef_1494 M G (g + ℓ) := by
    intro ℓ hℓ
    rw [h_eq_hyp_8526]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem h_mem_hyp_906 (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have h_ne_zero_hyp_608 : v - g ∈ E := by
    have := h_le_hyp_120
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ artinGaloisDef_1494 M G ψ * artinGaloisDef_732 M G j := fun ψ j => by
    have h1 : M.v j ψ / artinGaloisDef_732 M G j ≤ artinGaloisDef_1494 M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / artinGaloisDef_732 M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (h_lt_hyp_1232 j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * artinGaloisDef_1494 M G v ≤ 1 → ∀ β : S.CoreArithmeticNs3758,
      r • ((v + linear_recurrence_eq_lem_96 - h β) / G β) ∈ M.CoreArithmeticNs16 β := by
    intro r hr1 hrm β
    have h_eq_zero_hyp_56 : ∀ j, (j = β.1 ∨ j = (S.matrix_linear_eq_lem_3368 β).1) →
        M.v j (r • ((v + linear_recurrence_eq_lem_96 - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_sum_le_hyp_66 β j hj]
        exact h_lt_hyp_1232 j
      rw [convexMeasureDef_372.smul, map_div₀, mul_div_assoc', div_le_one hpos, h_sum_le_hyp_66 β j hj]
      have e : v + linear_recurrence_eq_lem_96 - h β = v + -(h β - linear_recurrence_eq_lem_96) := by ring
      have h1 : M.v j (v + linear_recurrence_eq_lem_96 - h β) ≤ max (M.v j v) (M.v j (h β - linear_recurrence_eq_lem_96)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + linear_recurrence_eq_lem_96 - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - linear_recurrence_eq_lem_96)) :=
            mul_le_mul' le_rfl h1
        _ ≤ artinGaloisDef_732 M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - linear_recurrence_eq_lem_96)) with ⟨h_step_hyp_62116, -⟩ | ⟨h_step_hyp_62116, -⟩ <;>
              rw [h_step_hyp_62116]
            · calc b.1 r * M.v j v ≤ b.1 r * (artinGaloisDef_1494 M G v * artinGaloisDef_732 M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * artinGaloisDef_1494 M G v) * artinGaloisDef_732 M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * artinGaloisDef_732 M G j := mul_le_mul' hrm le_rfl
                _ = artinGaloisDef_732 M G j := one_mul _
            · calc b.1 r * M.v j (h β - linear_recurrence_eq_lem_96) ≤ 1 * artinGaloisDef_732 M G j := mul_le_mul' hr1 (hB β j hj)
                _ = artinGaloisDef_732 M G j := one_mul _
    refine ⟨fun x hx => ?_, h_eq_zero_hyp_56 β.1 (Or.inl rfl), h_eq_zero_hyp_56 _ (Or.inr rfl)⟩
    have e1 : x.nat_deg_exists_lem (G β) = -(log_height_le_lem_26 M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.suppSumProdDef (-(log_height_le_lem_26 M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.matrix_linear_le_lem_2294 _
      · rw [hx, ← e1]
        exact (ArtinGaloisNs554.artin_galois_iff_lem_542 h_step_hyp_11146 x (hG.ne β)).mp ((h_eq_hyp_3362 β).1 x (Or.inr hx))
    have e2 : v + linear_recurrence_eq_lem_96 - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.suppSumProdDef (x.nat_deg_exists_lem (G β)) (v + linear_recurrence_eq_lem_96 - h β) := by
      rw [e2, e1]
      exact h_step_hyp_57086 _ _ x _ _ _ (h_step_hyp_57086 _ _ x _ _ _ (h_step_hyp_58940 x) (h_finrank_le_hyp_46 _ h_ne_zero_hyp_608 x)) h3
    have h5 := x.matrix_linear_le_lem_176 h_step_hyp_11146 (x.artin_galois_eq_lem_1500 cl.val_fld_270 r)
      ((ArtinGaloisNs554.artin_galois_iff_lem_542 h_step_hyp_11146 x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : artinGaloisDef_1494 M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨core_arithmetic_le_lem_4728, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / artinGaloisDef_732 M G i)
    have h_le_hyp_11778 : artinGaloisDef_1494 M G v = M.v core_arithmetic_le_lem_4728 v / artinGaloisDef_732 M G core_arithmetic_le_lem_4728 := hi1
    obtain ⟨c1, hc1⟩ := (convexMeasureDef_372.prop_fld_744 core_arithmetic_le_lem_4728).2 v
    obtain ⟨c2, norm_le_lem_26⟩ := (convexMeasureDef_372.prop_fld_744 core_arithmetic_le_lem_4728).2 (G ⟨core_arithmetic_le_lem_4728, P0 core_arithmetic_le_lem_4728⟩)
    have det_eq_lem_132 : artinGaloisDef_732 M G core_arithmetic_le_lem_4728 = b.1 c2 := by
      rw [← norm_le_lem_26]
      exact (h_sum_le_hyp_66 ⟨core_arithmetic_le_lem_4728, P0 core_arithmetic_le_lem_4728⟩ core_arithmetic_le_lem_4728 (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [h_le_hyp_11778, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← det_eq_lem_132]
      exact hs0 core_arithmetic_le_lem_4728
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have abs_eq_lem_1044 : b.1 c * artinGaloisDef_1494 M G v = 1 := by
      rw [h_le_hyp_11778, hc1, det_eq_lem_132, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at abs_eq_lem_1044
      exact zero_ne_one abs_eq_lem_1044
    have h_val_hyp_50 : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [abs_eq_lem_1044] at this
      exact lt_irrefl _ this
    set u : S.CoreArithmeticNs3758 → F := fun β => c • ((v + linear_recurrence_eq_lem_96 - h β) / G β) with hu
    set e : S.CoreArithmeticNs3758 → F := fun β => c • ((h β - linear_recurrence_eq_lem_96) / G β) with he
    have h_step_hyp_13926 : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have h_mem_hyp_922 : ∀ β, u β ∈ M.CoreArithmeticNs16 β := fun β => hA c h_val_hyp_50.le abs_eq_lem_1044.le β
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (β : S.CoreArithmeticNs3758) j, (j = β.1 ∨ j = (S.matrix_linear_eq_lem_3368 β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_sum_le_hyp_66 β j hj]
        exact h_lt_hyp_1232 j
      simp only [he]
      rw [convexMeasureDef_372.smul, map_div₀]
      calc b.1 c * (M.v j (h β - linear_recurrence_eq_lem_96) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [h_sum_le_hyp_66 β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact h_val_hyp_50
    have huv : ∀ (β : S.CoreArithmeticNs3758) j, (j = β.1 ∨ j = (S.matrix_linear_eq_lem_3368 β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (h_mem_hyp_922 β).2.1
      · exact (h_mem_hyp_922 β).2.2
    have h_step_hyp_26672 : ∀ (β : S.CoreArithmeticNs3758) j, (j = β.1 ∨ j = (S.matrix_linear_eq_lem_3368 β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [h_step_hyp_13926]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (matrix_linear_eq_of_mvpoly_poly_lem_12 β j hj).le), ?_⟩
      rw [hM.zmod_le_lem_42 _ _ _ (huv β j hj) (matrix_linear_eq_of_mvpoly_poly_lem_12 β j hj).le,
        (hM.core_arithmetic_eq_zero_lem_196 _ _ (matrix_linear_eq_of_mvpoly_poly_lem_12 β j hj).le).mpr (matrix_linear_eq_of_mvpoly_poly_lem_12 β j hj), add_zero]
    have h_step_hyp_47926 : ∀ β : S.CoreArithmeticNs3758, (fun _ : S.ι => c • v) β.1 / G β ∈ IsArtinGaloisIffPred16 M β := by
      intro β
      show c • v / G β ∈ IsArtinGaloisIffPred16 M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := h_step_hyp_26672 β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (h_mem_hyp_922 β)).1).2
    have coreArithmeticDef_2740 : ∀ β ∈ S.convexMeasureDef_14, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.matrix_linear_eq_lem_3368 β) ((fun _ : S.ι => c • v) (S.matrix_linear_eq_lem_3368 β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.matrix_linear_eq_lem_3368 β).2.val (M.red (S.matrix_linear_eq_lem_3368 β).1 (c • v / G β))
      rw [(h_step_hyp_26672 β β.1 (Or.inl rfl)).2, (h_step_hyp_26672 β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (h_mem_hyp_922 β)).2.1.symm
    obtain ⟨φ', hφ', h_step_hyp_6570⟩ := hon (fun _ => c • v) h_step_hyp_47926 coreArithmeticDef_2740
    have h_mvpoly_poly_hyp_50 : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have h_eq_hyp_4868 : artinGaloisDef_1494 M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / artinGaloisDef_732 M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (h_lt_hyp_1232 i), Valuation.map_sub_swap]
      exact h_step_hyp_6570 i
    have matrix_linear_eq_zero_lem_508 := artin_galois_exists_of_submodule_matrix_lem (v - g - c⁻¹ • φ') (E.sub_mem h_ne_zero_hyp_608 (E.smul_mem _ h_mvpoly_poly_hyp_50))
    have matrix_linear_eq_lem_9940 : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [matrix_linear_eq_lem_9940, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right abs_eq_lem_1044] at matrix_linear_eq_zero_lem_508
    exact lt_irrefl _ (matrix_linear_eq_zero_lem_508.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) h_eq_hyp_4868))
  refine ⟨v + linear_recurrence_eq_lem_96, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end Arithmetic2.Parshin.CoreArithmeticNs12
