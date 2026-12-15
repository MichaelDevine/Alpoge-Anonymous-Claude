import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module

namespace MatrixLinearNs2356

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
theorem witt_subspace_le_lem_98 {D : SchemesCurvesNs8 k F} (h : 0 ≤ D) : 0 ≤ D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [MatrixLinearNs232 k F] in
theorem polynomial_rings_eq_lem_1690 (P : Place k F) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (1 : ℤ) : SchemesCurvesNs8 k F) = 1 := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

theorem card_exists_lem_108 {D : SchemesCurvesNs8 k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.deg_ne_lem → ∃ D' : SchemesCurvesNs8 k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.deg_ne_lem = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [SchemesCurvesNs8.deg_ne_lem]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, IsPolyCoeffNatDegLePred6⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have h_zmod_eq_hyp_14 : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [h_zmod_eq_hyp_14] at IsPolyCoeffNatDegLePred6
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, IsPolyCoeffNatDegLePred6, polynomial_rings_eq_lem_1690]
      push_cast
      ring

end MatrixLinearNs2356

open MatrixLinearNs2356 in
theorem matrix_linear_eq_lem_4556 : IsArtinGaloisEqPred1244 := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.val_fld_3990 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have h_subset_hyp_30 : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : Place k F → ℤ := fun P => Finset.univ.sup' coeff_ne_zero_of_val_lem fun i => -P.nat_deg_exists_lem (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.val_fld_6160 k F (b i) (polynomial_rings_eq_lem_496 i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra core_arithmetic_eq_lem_7230
    have h_poly_mem_hyp_8 : ∀ i, P.nat_deg_exists_lem (b i) = 0 := fun i => by
      by_contra h
      exact core_arithmetic_eq_lem_7230 ⟨i, h⟩
    apply hP
    simp only [φ, h_poly_mem_hyp_8, neg_zero, Finset.sup'_const]
  let E : SchemesCurvesNs8 k F := SchemesCurvesNs8.wittCoeffWittDef φ
  have hE : ∀ P, E P = φ P := SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 φ hφ
  have IsSumExistsPred28 : ∀ P i, -P.nat_deg_exists_lem (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.nat_deg_exists_lem (b i)) (Finset.mem_univ i)
  have h_exists_hyp_178 : ∀ P, ∃ i, E P = -P.nat_deg_exists_lem (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem fun i => -P.nat_deg_exists_lem (b i)
    exact ⟨i, (hE P).trans hi⟩
  have h_mem_hyp_1196 : ∀ i, b i ∈ matrixDef_200 k E := fun i => by
    rw [hL.val_fld_2362]
    intro P
    exact Or.inr (by have := IsSumExistsPred28 P i; omega)
  have h_le_hyp_4134 : U ≤ matrixDef_200 k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_mem_hyp_1196 i)
  have h_le_hyp_9286 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := h_exists_hyp_178 P
    have hm : b i ∈ matrixDef_200 k ((2 : ℤ) • X.K + 0) := hU (h_subset_hyp_30 i)
    have h1 := (((hL.val_fld_2362 k F _ _).mp hm) P).resolve_left (polynomial_rings_eq_lem_496 i)
    simp only [add_zero] at h1
    omega
  have h_deg_hyp_8 : ((2 : ℤ) • X.K).deg_ne_lem = 4 * (genus k F : ℤ) - 4 := by
    rw [SchemesCurvesNs8.matrix_linear_le_lem_708, hL.val_fld_2456 k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp h_le_hyp_9286 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h_step_hyp_35106 : E.deg_ne_lem ≤ 4 * (genus k F : ℤ) - 4 := by
    have := witt_subspace_le_lem_98 hD0
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_deg_hyp_8] at this
    omega
  refine ⟨E, ⟨h_le_hyp_4134, fun P => ?_⟩, ?_, h_step_hyp_35106⟩
  · obtain ⟨i, hi⟩ := h_exists_hyp_178 P
    exact ⟨b i, h_subset_hyp_30 i, polynomial_rings_eq_lem_496 i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, IsPolyCoeffNatDegLePred6⟩ := card_exists_lem_108 hD0 (c + 1) (by
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_deg_hyp_8]
    push_cast
    omega)
  have h_lt_hyp_2162 : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have h_le_hyp_15224 : U ≤ matrixDef_200 k ((2 : ℤ) • X.K - D) := h_le_hyp_4134.trans (artin_galois_le_lem_3462 hL.val_fld_2362 h_lt_hyp_2162)
  have h_eq_hyp_898 : ((2 : ℤ) • X.K - D).deg_ne_lem = 4 * (genus k F : ℤ) - 4 - (c + 1) := by
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_deg_hyp_8, IsPolyCoeffNatDegLePred6]
    push_cast
    ring
  have h_le_hyp_1704 := hL.val_fld_3828 k F ((2 : ℤ) • X.K - D) (by rw [h_eq_hyp_898]; omega)
  have : FiniteDimensional k (matrixDef_200 k ((2 : ℤ) • X.K - D)) := hL.val_fld_3990 k F _
  have hmono := Submodule.finrank_mono h_le_hyp_15224
  rw [h_eq_hyp_898] at h_le_hyp_1704
  have : (finrank k U : ℤ) ≤ finrank k (matrixDef_200 k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end Arithmetic2.CoreArithmeticNs3662.Pair
