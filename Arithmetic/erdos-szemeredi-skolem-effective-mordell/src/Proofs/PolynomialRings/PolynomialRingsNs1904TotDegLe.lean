module
public import Proofs.PolynomialRings.PolynomialRingsNs1904CoreArithmeticMem
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsEq
public import Mathlib.Data.Fintype.Option
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

private theorem tot_deg_le_of_mvpoly_poly_lem_276 {σ : Type} (p : MvPolynomial σ ℤ) : (mvpolyPolyIdealDef_42 ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem polynomial_rings_prop_lem_1530 {g M : ℕ} {η : Type} [DecidablePred (IsCombinatoricsGraphEqPred32 (g := g) (M := M))]
    (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) :
    mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := η) n) =
      ∑ i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ},
        n i.1 • mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := η) i.1) := by
  have h_abs_hyp_36 : ∀ σ, mvpolyPolyIdealDef_42 ℚ (C (n σ) * mvpolyPolyDef_688 (η := η) σ) = n σ • mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := η) σ) := by
    intro σ
    rw [map_mul, mvpolyPolyIdealDef_42, map_C, zsmul_eq_mul]
    congr 1
  rw [mvpolyPolyDef_1282, map_sum]
  simp_rw [h_abs_hyp_36]
  rw [← Fintype.sum_subtype_add_sum_subtype (IsCombinatoricsGraphEqPred32 (g := g) (M := M))]
  have witt_subspace_eq_zero_lem_174 : ∑ i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // ¬ IsCombinatoricsGraphEqPred32 σ},
      n i.1 • mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [witt_subspace_eq_zero_lem_174, add_zero]

theorem polynomial_rings_eq_lem_1972 : IsWittSubspaceEqPred390 := by
  classical
  intro G G' hL hT g M s P hg hP
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := hL.1
  obtain ⟨σ₀, n₂, h_step_hyp_18170⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.core_arithmetic_mem_lem_502 hT
  have h_mem_hyp_2074 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.mvpolyPolyIdealDef_2 := fun j => (hf j).1
  obtain ⟨h_step_hyp_41162, hn₂, h₀, -, hreg⟩ := (polynomial_rings_iff_of_mvpoly_poly_lem_124 f hfP h_mem_hyp_2074 σ₀ n₂).1 h_step_hyp_18170
  have hidx : card P.WittSubspaceNs16 ≤ s := by
    obtain ⟨τ, _, y, hy, sumDef_588⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) sumDef_588.2.1
  let ν := {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (polynomial_rings_le_lem_674 h_step_hyp_55074 (hP.level))
  have h4 : 4 ^ g ≤ G s := matrix_linear_le_of_matrix_abs_lem_8 h_step_hyp_55074 (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := h_step_hyp_55074.core_arithmetic_le_lem_262 2 s
  have det_eq_lem_132 : G s + 1 ≤ G^[2] s := by
    have := h_step_hyp_55074.witt_subspace_le_lem_236 (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.WittSubspaceNs16 + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.WittSubspaceNs16 + (G s + 1) ≤ G^[3] s := h_step_hyp_55074.log_le_lem_14 (hidx.trans hs1) det_eq_lem_132
    have h_eq_hyp_9622 : card ν ≤ G^[3] s := h_step_hyp_55074.up hν (by norm_num)
    exact h_step_hyp_55074.log_le_lem_14 h3 h_eq_hyp_9622
  have h_le_hyp_6126 : G s ≤ G^[4] s := h_step_hyp_55074.up (x := G s) (i := 1) (by simp) (by norm_num)
  let mvpolyPolyProdDef_12 : Option (Fin (G s)) → MvPolynomial P.WittSubspaceNs16 ℚ := fun o =>
    o.elim (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀)) fun j => mvpolyPolyIdealDef_42 ℚ (f j)
  let h : ν → MvPolynomial P.WittSubspaceNs16 ℚ := fun i => mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) i.1)
  have h_step_hyp_35008 : ∀ o, (mvpolyPolyProdDef_12 o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (tot_deg_le_of_mvpoly_poly_lem_276 _).trans ((polynomial_rings_prop_lem_406 σ₀).trans (h4.trans h_le_hyp_6126))
    · exact (tot_deg_le_of_mvpoly_poly_lem_276 _).trans (((hf j).2.1).trans h_le_hyp_6126)
  have h_step_hyp_48972 : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (tot_deg_le_of_mvpoly_poly_lem_276 _).trans ((polynomial_rings_prop_lem_406 i.1).trans (h4.trans h_le_hyp_6126))
  have h_step_hyp_34394 : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range mvpolyPolyProdDef_12) → x ∈ Ideal.span (Set.range mvpolyPolyProdDef_12) := by
    intro x hx
    rw [← polynomial_rings_prop_lem_1530 n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', h_step_hyp_42728, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.WittSubspaceNs16 (Option (Fin (G s))) ν mvpolyPolyProdDef_12 h
    (fun i => n₂ i.1) hsum h_step_hyp_35008 h_step_hyp_48972 h_step_hyp_34394
  let n₃ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ := fun σ =>
    if hσ : IsCombinatoricsGraphEqPred32 σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ := fun σ coeff_ne_zero_of_val_lem => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  have h_step_hyp_59670 : mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [polynomial_rings_prop_lem_1530 n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have h_step_hyp_51196 : ∀ x, mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := P.η) n₃) * x ∈ mvpolyPolyIdealDef_46 P f σ₀ → x ∈ mvpolyPolyIdealDef_46 P f σ₀ := by
    intro x hx
    rw [h_step_hyp_59670] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (polynomial_rings_iff_of_mvpoly_poly_lem_124 f hfP h_mem_hyp_2074 σ₀ n₃).2 ⟨h_step_hyp_41162, hn₃, h₀,
    witt_subspace_prop_of_mvpoly_poly_lem_204 f hfP h_mem_hyp_2074 σ₀ n₃ h_step_hyp_51196, h_step_hyp_51196⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : IsCombinatoricsGraphEqPred32 σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact h_step_hyp_42728 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
