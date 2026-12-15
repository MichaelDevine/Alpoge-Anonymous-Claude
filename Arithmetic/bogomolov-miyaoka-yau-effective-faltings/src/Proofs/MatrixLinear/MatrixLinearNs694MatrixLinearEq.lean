import Proofs.MatrixLinear.MatrixLinearNs694SumEq1522

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs694

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem matrix_linear_eq_lem_2226 {N : CoreArithmeticNs172 L t} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : WittSubspaceNs60 N ν e) : WittSubspaceNs60 N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem matrix_linear_eq_lem_11656 {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem tensor_liouville_prop_of_tendsto_lem_20 (h_step_hyp_58122 : ArtinGaloisStruct36) (hC : LinearRecurrenceNs64) (hS : SubmoduleStruct86) (hB : LinIndepStruct2) (hb : CoreArithmeticValuesNs L t)
    (hM : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : WittSubspaceNs60 N ν e) (ha : MatrixLinearLocalNs ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : SchemesCurvesNs8 L N.1, 0 ≤ D.deg_ne_lem ∧
      (D.deg_ne_lem : ℝ) ≤ finrank L⟮t⟯ N.1 * (submoduleDef_78 ν (.span Ω (Set.range e)) -
        submoduleDef_78 ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ matrixDef_200 L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with h_step_hyp_45208
  obtain ⟨h_mem_hyp_2336, π, hsurj, h_step_hyp_50286, h_step_hyp_30152, hsum, -⟩ := hM.card_le_lem_860 N
  have := h_mem_hyp_2336
  have hloc : ∀ b : ArtinGaloisDefsNs6 L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < convex_measure_eq_lem_7024 Ω (ν b) e' ∧
      convex_measure_eq_lem_7024 Ω (ν b) e = convex_measure_eq_lem_7024 Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    matrix_linear_prop_of_lin_indep_submodule_lem_4 (h_step_hyp_58122 Ω V V b.1).sub (h_step_hyp_58122 Ω V V b.1).matrix_prod_eq_lem_10 e he (ha.1 b)
  choose β h_lt_hyp_2036 h_lt_hyp_1372 hvol polynomial_rings_le_of_mvpoly_poly_lem_152 h_exists_hyp_178 using hloc
  have h_step_hyp_3454 : ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := h_exists_hyp_178 b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, h_step_hyp_45208]
    rw [sum_eq_lem_1522, h4, one_smul] at h2
    have h5 := polynomial_rings_le_of_mvpoly_poly_lem_152 b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have h_step_hyp_10732 : ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (h_step_hyp_3454 b b' hs) (h_step_hyp_3454 b' b fun a ha => (hs a ha).symm)
  have h_le_hyp_2972 : ∀ b, β b ≤ 1 := by
    intro b
    have h := polynomial_rings_le_of_mvpoly_poly_lem_152 b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have h_le_hyp_13916 : ∀ b, 0 ≤ matrixLinearDef_900 (β b) := fun b => by
    rw [← matrix_linear_eq_zero_lem_146]
    exact log_sum_prod_ne_zero_lem (h_lt_hyp_2036 b) (h_le_hyp_2972 b)
  have hκ : ∀ b, matrixLinearDef_900 (β b) = matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) - matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e') := by
    intro b
    rw [hvol b, artin_galois_le_lem_1172 (h_lt_hyp_1372 b).ne' (h_lt_hyp_2036 b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : MatrixLinearLocalNs ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have matrix_linear_eq_zero_lem_1192 : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have h_eq_hyp_4780 := hB L Ω t hb V V V ν n e' ha' matrix_linear_eq_zero_lem_1192
  have h_step_hyp_37360 : ConvexMeasureNs18 fun b => matrixLinearDef_900 (β b) := by
    rw [funext hκ]
    exact ConvexMeasureNs18.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 h_eq_hyp_4780.1
  have h_eq_hyp_8354 : integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (β b)) =
      submoduleDef_78 ν (Submodule.span Ω (Set.range e)) - submoduleDef_78 ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, h_eq_hyp_4780.2.1]
    exact hM.val_fld_2324.core_arithmetic_prop_lem_12 hM.both hBe.1 h_eq_hyp_4780.1
  set IsConvexMeasureLtPred50 := Function.surjInv hsurj with h_step_hyp_42982
  have h_le_hyp_8214 : ∀ P, π (IsConvexMeasureLtPred50 P) = P := Function.surjInv_eq hsurj
  set h_step_hyp_45810 : Place L N.1 → ℝ := fun P => matrixLinearDef_900 (β (IsConvexMeasureLtPred50 P)) / (IsConvexMeasureLtPred50 P).tensor_liouville_prop_lem_2 N with h_step_hyp_31168
  have hfin : (Function.support h_step_hyp_45810).Finite := by
    obtain ⟨-, matrix_linear_ne_zero_lem_686⟩ := h_step_hyp_37360
    obtain ⟨s, hs⟩ := hM.finite N _ matrix_linear_ne_zero_lem_686
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have coeff_ne_zero_of_val_lem : matrixLinearDef_900 (β (IsConvexMeasureLtPred50 P)) ≠ 0 := fun h0 => hP (by simp [h_step_hyp_31168, h0])
    rcases hs (IsConvexMeasureLtPred50 P) with h0 | ⟨b', hb', finrank_le_lem_260⟩
    · exact absurd h0 coeff_ne_zero_of_val_lem
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((h_step_hyp_50286 _ _).2 finrank_le_lem_260).symm.trans (h_le_hyp_8214 P)⟩
  set ψ : Place L N.1 →₀ ℝ := Finsupp.ofSupportFinite h_step_hyp_45810 hfin with h_step_hyp_45494
  have hψ : ∀ P, ψ P = matrixLinearDef_900 (β (IsConvexMeasureLtPred50 P)) / (IsConvexMeasureLtPred50 P).tensor_liouville_prop_lem_2 N := fun P => rfl
  have hu : ∀ b : ArtinGaloisDefsNs6 L t, 0 < b.tensor_liouville_prop_lem_2 N := fun b => (hM.deriv_norm_eventually_lem N b).1
  have h_le_hyp_3468 : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (h_le_hyp_13916 _) (hu _).le
  have h_step_hyp_26934 : ∀ b, matrixLinearDef_900 (β b) = ψ (π b) * b.tensor_liouville_prop_lem_2 N := by
    intro b
    have hs' : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (IsConvexMeasureLtPred50 (π b)) b := (h_step_hyp_50286 _ _).1 (h_le_hyp_8214 (π b))
    rw [hψ, h_step_hyp_10732 _ _ hs', matrix_linear_eq_lem_11656 hs', div_mul_cancel₀ _ (hu b).ne']
  have h_step_hyp_32608 : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (submoduleDef_78 ν (Submodule.span Ω (Set.range e)) - submoduleDef_78 ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) = fun b => matrixLinearDef_900 (β b) := funext fun b => (h_step_hyp_26934 b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, h_eq_hyp_8354] at h
    rw [h]
    field_simp
  set D : SchemesCurvesNs8 L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with h_step_hyp_8568
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold SchemesCurvesNs8.deg_ne_lem
    rw [h_step_hyp_8568, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (h_le_hyp_3468 P)
  · unfold SchemesCurvesNs8.deg_ne_lem
    rw [h_step_hyp_8568, Finsupp.sum_mapRange_index (fun _ => rfl), ← h_step_hyp_32608]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.val_fld_2362 L N.1 D x]
    intro P
    simp only [h_step_hyp_8568, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (IsConvexMeasureLtPred50 P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (polynomial_rings_le_of_mvpoly_poly_lem_152 (IsConvexMeasureLtPred50 P) y x).trans (hy (IsConvexMeasureLtPred50 P))
    have h0 : 0 ≤ matrixLinearDef_900 (β (IsConvexMeasureLtPred50 P)) + matrixLinearDef_900 ((IsConvexMeasureLtPred50 P).1 (x : Ω)) := by
      rw [← artin_galois_le_lem_1172 (h_lt_hyp_2036 _).ne' hxb.ne', ← matrix_linear_eq_zero_lem_146]
      exact log_sum_prod_ne_zero_lem (mul_pos (h_lt_hyp_2036 _) hxb) hlb
    have ho := h_step_hyp_30152 (IsConvexMeasureLtPred50 P) x
    rw [h_le_hyp_8214 P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs694
