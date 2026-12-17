module
public import Proofs.MvPolynomial.MvpolyIdealRingHomMem3
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq5
public import Mathlib.Data.Fintype.Option
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

private theorem mvpoly_le_lem_270 {σ : Type} (p : MvPolynomial σ ℤ) : (aux_sym_1546 ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem sum_lem_200 {g M : ℕ} {η : Type} [DecidablePred (auxDef_13019 (g := g) (M := M))]
    (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → auxDef_13019 σ) :
    aux_sym_1546 ℚ (mvpolySumDef_42 (η := η) n) =
      ∑ i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ},
        n i.1 • aux_sym_1546 ℚ (mvpolyProdDef_11 (η := η) i.1) := by
  have h_step_12338 : ∀ σ, aux_sym_1546 ℚ (C (n σ) * mvpolyProdDef_11 (η := η) σ) = n σ • aux_sym_1546 ℚ (mvpolyProdDef_11 (η := η) σ) := by
    intro σ
    rw [map_mul, aux_sym_1546, map_C, zsmul_eq_mul]
    congr 1
  rw [mvpolySumDef_42, map_sum]
  simp_rw [h_step_12338]
  rw [← Fintype.sum_subtype_add_sum_subtype (auxDef_13019 (g := g) (M := M))]
  have aux_sym_6647 : ∑ i : {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // ¬ auxDef_13019 σ},
      n i.1 • aux_sym_1546 ℚ (mvpolyProdDef_11 (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [aux_sym_6647, add_zero]

theorem aux_decl_605 : auxDef_3377 := by
  classical
  intro G G' hL hT g M s P hg hP
  have h_step_48755 : aux_sym_8606 G := hL.1
  obtain ⟨σ₀, n₂, h_step_16059⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.aux_sym_4179 hT
  have h_step_26873 : ∀ F ∈ P.aux_decl_323, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.aux_decl_323 := fun j => (hf j).1
  obtain ⟨h_step_36334, hn₂, h₀, -, hreg⟩ := (iff_of_mvpoly_ideal_lem_10 f hfP h_step_26873 σ₀ n₂).1 h_step_16059
  have hidx : card P.AuxNs73 ≤ s := by
    obtain ⟨τ, _, y, hy, aux_sym_9871⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) aux_sym_9871.2.1
  let ν := {σ : aux_sym_10374 g 2 → aux_sym_10374 g M // auxDef_13019 σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (card_le_lem_159 h_step_48755 (hP.level))
  have h4 : 4 ^ g ≤ G s := aux_le_lem_1641 h_step_48755 (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := h_step_48755.aux_sym_582 2 s
  have aux_sym_4074 : G s + 1 ≤ G^[2] s := by
    have := h_step_48755.aux_le_lem_2123 (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.AuxNs73 + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.AuxNs73 + (G s + 1) ≤ G^[3] s := h_step_48755.aux_sym_266 (hidx.trans hs1) aux_sym_4074
    have h_step_54981 : card ν ≤ G^[3] s := h_step_48755.up hν (by norm_num)
    exact h_step_48755.aux_sym_266 h3 h_step_54981
  have h_step_22058 : G s ≤ G^[4] s := h_step_48755.up (x := G s) (i := 1) (by simp) (by norm_num)
  let aux_sym_3294 : Option (Fin (G s)) → MvPolynomial P.AuxNs73 ℚ := fun o =>
    o.elim (aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀)) fun j => aux_sym_1546 ℚ (f j)
  let h : ν → MvPolynomial P.AuxNs73 ℚ := fun i => aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) i.1)
  have h_step_30869 : ∀ o, (aux_sym_3294 o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (mvpoly_le_lem_270 _).trans ((mvpoly_le_lem_73 σ₀).trans (h4.trans h_step_22058))
    · exact (mvpoly_le_lem_270 _).trans (((hf j).2.1).trans h_step_22058)
  have h_step_43335 : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (mvpoly_le_lem_270 _).trans ((mvpoly_le_lem_73 i.1).trans (h4.trans h_step_22058))
  have h_step_30317 : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range aux_sym_3294) → x ∈ Ideal.span (Set.range aux_sym_3294) := by
    intro x hx
    rw [← sum_lem_200 n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', h_step_37733, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.AuxNs73 (Option (Fin (G s))) ν aux_sym_3294 h
    (fun i => n₂ i.1) hsum h_step_30869 h_step_43335 h_step_30317
  let n₃ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ := fun σ =>
    if hσ : auxDef_13019 σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → auxDef_13019 σ := fun σ aux_sym_8036 => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at aux_sym_8036
    exact aux_sym_8036 rfl
  have h_step_52810 : aux_sym_1546 ℚ (mvpolySumDef_42 (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [sum_lem_200 n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have h_step_45340 : ∀ x, aux_sym_1546 ℚ (mvpolySumDef_42 (η := P.η) n₃) * x ∈ mvpolyIdealDef_10 P f σ₀ → x ∈ mvpolyIdealDef_10 P f σ₀ := by
    intro x hx
    rw [h_step_52810] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (iff_of_mvpoly_ideal_lem_10 f hfP h_step_26873 σ₀ n₃).2 ⟨h_step_36334, hn₃, h₀,
    ne_zero_of_mvpoly_ideal_lem_3 f hfP h_step_26873 σ₀ n₃ h_step_45340, h_step_45340⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : auxDef_13019 σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact h_step_37733 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end aux_sym_5167.aux_sym_6953.AuxNs5683
