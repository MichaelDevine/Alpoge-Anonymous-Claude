import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem abs_eq_zero_lem_70 {L : Type} [Field L] (G : L[X][X]) (n : ℕ) : ∀ v, IsMatrixLinearPropPred40 G n v → IsMatrixLinearPropPred40 (swap G) n v := by
  induction n with
  | zero => exact fun v _ => witt_subspace_iff_lem_110 _ v
  | succ n ih =>
    intro v h
    rw [witt_subspace_iff_lem_22] at h ⊢
    rw [Bivariate.swap_swap_apply]
    exact ⟨h.2.1, h.1, fun r hr => ih r (h.2.2.2 r hr), fun r hr => ih r (h.2.2.1 r hr)⟩

private theorem matrix_linear_prop_lem_644 {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) {z : L × L} (hz : ev G z = 0) : ev H z = 0 := by
  obtain ⟨R, rfl⟩ := h
  unfold ev at hz ⊢
  rw [evalEval_mul, hz, zero_mul]

theorem core_arithmetic_eq_lem_2660 : WittSubspaceStruct134 → CoeffNatDegStruct → ArtinGaloisNs1898 → CoreArithmeticNs3744 → CoreArithmeticNs2 → WittSubspaceStruct238 := by
  intro val_fld_2868 val_fld_4142 matrix_linear_prop_lem_1382 e1 witt_subspace_eq_lem_2668 K L _ _ _ _ S CoreArithmeticNs1748 h_eq_hyp_1070
  have one : ∀ (S : ConvexMeasureNs30 K L) (CoreArithmeticNs1748 towerBound : L[X][X]), S.CombinatoricsGraphNs34 CoreArithmeticNs1748 → S.IsCardLtPred4 CoreArithmeticNs1748 towerBound → polyNatDegDef towerBound = 1 := by
    intro S CoreArithmeticNs1748 towerBound hp hh
    obtain ⟨ρ, hρ⟩ := e1 K L S CoreArithmeticNs1748 towerBound hp.1 hh
    by_contra h
    exact witt_subspace_eq_lem_2668 K L S CoreArithmeticNs1748 towerBound towerBound ρ ρ ⟨hp, hh, hh, hρ, hρ, le_rfl, (mul_comm _ _).le, fun h' => h h'.1⟩
  have matrix_linear_eq_lem_2540 := fun G : L[X][X] => val_fld_4142 L S.P.m S.P.m 0 0 G 0
  have submodule_abs_mem_lem_20 : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (matrix_linear_eq_lem_2540 G).2.2.2.2.2.2.1 (x, y)
  obtain ⟨Λ', hΛ⟩ := val_fld_2868 K L S.s S.s' S.P.p₀ S.Λ
  let S' : ConvexMeasureNs30 K L := ⟨S.P, S.U, S.s', S.s, Λ', S.A', S.A, S.X, S.t, S.hD, S.hU, hΛ ▸ S.hwt, S.hX, S.fits', S.convex_measure_eq_zero_lem_160⟩
  have h_step_hyp_36452 : S'.CombinatoricsGraphNs34 (swap CoreArithmeticNs1748) :=
    ⟨⟨by simpa using h_eq_hyp_1070.1.1, (matrix_linear_eq_lem_2540 CoreArithmeticNs1748).2.2.2.1.1 h_eq_hyp_1070.1.2.1, fun x hx =>
      ⟨(submodule_abs_mem_lem_20 CoreArithmeticNs1748 _ _).trans (h_eq_hyp_1070.1.2.2 x hx).1, (submodule_abs_mem_lem_20 CoreArithmeticNs1748 _ _).trans (h_eq_hyp_1070.1.2.2 x hx).2⟩⟩,
      fun x hx => ⟨abs_eq_zero_lem_70 _ _ _ (h_eq_hyp_1070.2 x hx).2, abs_eq_zero_lem_70 _ _ _ (h_eq_hyp_1070.2 x hx).1⟩⟩
  have one' : ∀ towerBound, S.IsCardLtPred4 CoreArithmeticNs1748 towerBound → natDegDef_22 towerBound = 1 := by
    intro towerBound hh
    rw [← (matrix_linear_eq_lem_2540 towerBound).2.2.2.2.2.2.2.1]
    refine one S' (swap CoreArithmeticNs1748) (swap towerBound) h_step_hyp_36452 ⟨(matrix_linear_eq_lem_2540 towerBound).2.2.2.2.2.2.2.2.2.1 _ hh.1, _root_.map_dvd swap hh.2.1, ?_⟩
    refine hh.2.2.trans_le (card_le_card fun x hx => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (submodule_abs_mem_lem_20 towerBound _ _).trans (mem_filter.1 hx).2⟩
  have assoc : ∀ O₁ O₂, S.IsCardLtPred4 CoreArithmeticNs1748 O₁ → S.IsCardLtPred4 CoreArithmeticNs1748 O₂ → Associated O₁ O₂ := by
    intro O₁ O₂ h₁ h₂
    obtain ⟨ρ₁, r₁⟩ := e1 K L S CoreArithmeticNs1748 O₁ h_eq_hyp_1070.1 h₁
    obtain ⟨ρ₂, r₂⟩ := e1 K L S CoreArithmeticNs1748 O₂ h_eq_hyp_1070.1 h₂
    have a₁ := one S CoreArithmeticNs1748 O₁ h_eq_hyp_1070 h₁
    have a₂ := one S CoreArithmeticNs1748 O₂ h_eq_hyp_1070 h₂
    have b₁ := one' O₁ h₁
    have b₂ := one' O₂ h₂
    by_contra h
    rcases le_total ρ₁ ρ₂ with r | r
    · exact witt_subspace_eq_lem_2668 K L S CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂ ⟨h_eq_hyp_1070, h₁, h₂, r₁, r₂, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2⟩
    · exact witt_subspace_eq_lem_2668 K L S CoreArithmeticNs1748 O₂ O₁ ρ₂ ρ₁ ⟨h_eq_hyp_1070, h₂, h₁, r₂, r₁, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2.symm⟩
  obtain ⟨F, hF, cover, hfac⟩ := (matrix_linear_prop_lem_1382 L S.P.m CoreArithmeticNs1748 h_eq_hyp_1070.1.1 h_eq_hyp_1070.1.2.1).1
  have hm := S.P.prop_fld_212
  have hN : S.P.m ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
    omega
  have IsCoreArithmeticLePred502 : ((F.filter fun towerBound => ¬ S.IsCardLtPred4 CoreArithmeticNs1748 towerBound).biUnion S.on).card ≤ 2 * S.P.m * S.P.N := by
    refine (card_biUnion_le_card_mul _ _ S.P.N fun towerBound hO => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hF))
    obtain ⟨hO, hn⟩ := mem_filter.1 hO
    by_contra hc
    push Not at hc
    have inj : Function.Injective S.matrix_linear_le_lem_12 := fun a b h => S.s.injective (congrArg Prod.fst h)
    refine hn ⟨(hfac towerBound hO).2 ((S.on towerBound).image S.matrix_linear_le_lem_12) ?_ ?_ ?_ ?_, (hfac towerBound hO).1, hc⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s.injective h]
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s'.injective h]
    · rw [card_image_of_injective _ inj]; omega
  have card_le_of_mvpoly_poly_lem_20 : ∀ X' : Finset K, (∀ towerBound, S.IsCardLtPred4 CoreArithmeticNs1748 towerBound → S.on towerBound ⊆ X') → S.X.card ≤ X'.card + 2 * S.P.m * S.P.N := by
    intro X' h
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le X' _).trans (Nat.add_le_add_left IsCoreArithmeticLePred502 _))
    obtain ⟨towerBound, hO, hz⟩ := cover _ (h_eq_hyp_1070.1.2.2 x hx).1
    have hon : x ∈ S.on towerBound := mem_filter.2 ⟨hx, hz⟩
    by_cases hh : S.IsCardLtPred4 CoreArithmeticNs1748 towerBound
    · exact mem_union_left _ (h towerBound hh hon)
    · exact mem_union_right _ (mem_biUnion.2 ⟨towerBound, mem_filter.2 ⟨hO, hh⟩, hon⟩)
  by_cases hex : ∃ towerBound, S.IsCardLtPred4 CoreArithmeticNs1748 towerBound
  · obtain ⟨towerBound, hO⟩ := hex
    obtain ⟨detDef_12, dX⟩ := (val_fld_4142 L 1 1 0 0 towerBound 0).2.2.2.2.2.1.1 ⟨(one S CoreArithmeticNs1748 towerBound h_eq_hyp_1070 hO).le, (one' towerBound hO).le⟩
    have e : towerBound = C (C ((towerBound.coeff 1).coeff 1) * X + C ((towerBound.coeff 1).coeff 0)) * X +
        C (C ((towerBound.coeff 0).coeff 1) * X + C ((towerBound.coeff 0).coeff 0)) := by
      rw [← eq_X_add_C_of_natDegree_le_one (dX 1), ← eq_X_add_C_of_natDegree_le_one (dX 0)]
      exact eq_X_add_C_of_natDegree_le_one detDef_12
    refine ⟨(towerBound.coeff 1).coeff 1, (towerBound.coeff 0).coeff 1, (towerBound.coeff 1).coeff 0, (towerBound.coeff 0).coeff 0, ?_, S.on towerBound,
      filter_subset _ _, card_le_of_mvpoly_poly_lem_20 _ fun O h x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,
        matrix_linear_prop_lem_644 (assoc O towerBound h hO).dvd (mem_filter.1 hx).2⟩, fun x hx => ?_⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rw [h₁, h₂, h₃, h₄] at e
      exact hO.1.1.ne_zero (by simpa using e)
    · have h := (mem_filter.1 hx).2
      rw [e] at h
      simp only [ev, ConvexMeasureNs30.matrix_linear_le_lem_12, evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul, eval_C,
        eval_X] at h
      linear_combination h
  · exact ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, card_le_of_mvpoly_poly_lem_20 _ fun O h => absurd ⟨O, h⟩ hex,
      fun x hx => absurd hx (notMem_empty x)⟩

end MatrixLinearNs184.AbelianHeightsNs16
