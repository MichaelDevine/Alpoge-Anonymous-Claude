import Proofs.WittSubspace.RothTheoremWittCoeffEq
import Proofs.PolynomialRings.RothTheoremMvpolyPoly1090

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_mvpoly_poly_ne_zero_lem (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) F)) :
    ∃ α β : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      MvPolynomial.map (Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) →+* MatrixLinearNs370.AlgClosureLoc6 p).comp
      (Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) = Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p) :=
    RingHom.ext_int _ _
  have hc : (mvpolyPolyDef_1090 ℤ F).coeff d = polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 := by
    rw [coeff_eq_of_mvpoly_poly_lem_280 hF le_rfl, polynomial_rings_eq_of_mvpoly_poly_lem_288, coeff_eq_of_mvpoly_poly_lem_190 hF]
    simp
  have hunit : Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p) (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p]
    exact hp
  obtain ⟨matrix_linear_le_lem_842, h_step_hyp_32060⟩ : ∃ g : Polynomial (MatrixLinearNs370.AlgClosureLoc6 p), g = (mvpolyPolyDef_1090 ℤ F).map
      (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) :=
    ⟨_, rfl⟩
  have h_irred_hyp_62 : (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) F).IsHomogeneous d := hF.map _
  have h_inj_hyp_240 : mvpolyPolyDef_1090 (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) F) =
      matrix_linear_le_lem_842 := by
    rw [mvpoly_poly_eq_lem_104, h_step_hyp_32060]
  have h_cont_hyp_10 : Squarefree matrix_linear_le_lem_842 := by rw [← h_inj_hyp_240]; exact polynomial_rings_prop_of_mvpoly_poly_lem_218 h_irred_hyp_62 hsq
  have h_coeff_ne_zero_hyp_30 : matrix_linear_le_lem_842.coeff d ≠ 0 := by rw [h_step_hyp_32060, Polynomial.coeff_map, hc]; exact hunit
  have h_coeff_tot_deg_le_hyp_2 : matrix_linear_le_lem_842.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← h_inj_hyp_240]; exact nat_deg_le_of_mvpoly_poly_lem h_irred_hyp_62) h_coeff_ne_zero_hyp_30
  have hsep : matrix_linear_le_lem_842.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr h_cont_hyp_10
    | exact (PerfectField.separable_iff_squarefree (f := matrix_linear_le_lem_842)).2 h_cont_hyp_10
  have hnd : matrix_linear_le_lem_842.roots.Nodup := Polynomial.nodup_roots hsep
  have h_ne_zero_hyp_1994 : matrix_linear_le_lem_842 ≠ 0 := fun h => h_coeff_ne_zero_hyp_30 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card matrix_linear_le_lem_842.roots = d := by
    rw [← h_coeff_tot_deg_le_hyp_2]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits matrix_linear_le_lem_842)
    | exact (Polynomial.val_fld_1080 (IsAlgClosed.splits matrix_linear_le_lem_842)).symm
  have h_step_hyp_35856 : matrix_linear_le_lem_842.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, h_step_hyp_22344⟩ : ∃ r : Fin d → MatrixLinearNs370.AlgClosureLoc6 p,
      r = fun i => ((matrix_linear_le_lem_842.roots.toFinset.equivFinOfCardEq h_step_hyp_35856).symm i : MatrixLinearNs370.AlgClosureLoc6 p) := ⟨_, rfl⟩
  have h_inj_hyp_218 : Function.Injective r := by
    intro i j h
    rw [h_step_hyp_22344] at h
    exact (matrix_linear_le_lem_842.roots.toFinset.equivFinOfCardEq h_step_hyp_35856).symm.injective (Subtype.ext h)
  have h_step_hyp_43046 : ∀ i, matrix_linear_le_lem_842.IsRoot (r i) := by
    intro i
    have hm := ((matrix_linear_le_lem_842.roots.toFinset.equivFinOfCardEq h_step_hyp_35856).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h_ne_zero_hyp_1994] at hm
    rw [h_step_hyp_22344]
    exact hm
  have h_deriv_hyp_14 : ∀ i, matrix_linear_le_lem_842.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (h_step_hyp_43046 i)
  obtain ⟨h_eq_hyp_2088, h_step_hyp_62500⟩ : ∃ g : Polynomial (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      g = (mvpolyPolyDef_1090 ℤ F).map (Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) := ⟨_, rfl⟩
  have h_witt_hyp_20 : h_eq_hyp_2088.map WittVector.constantCoeff = matrix_linear_le_lem_842 := by
    rw [h_step_hyp_62500, Polynomial.map_map, hφc, h_step_hyp_32060]
  have h_step_hyp_42952 : h_eq_hyp_2088.coeff d = Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) := by
    rw [h_step_hyp_62500, Polynomial.coeff_map, hc]
  have h_coeff_eq_hyp_36 : (h_eq_hyp_2088.coeff d).coeff 0 = Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p) (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) := by
    rw [h_step_hyp_42952, ← hφ, ← RingHom.comp_apply, hφc]
  have h_step_hyp_37196 : IsUnit (h_eq_hyp_2088.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := MatrixLinearNs370.AlgClosureLoc6 p) _ ?_
    rw [h_coeff_eq_hyp_36]
    exact hunit
  have h_nat_deg_eq_hyp_34 : h_eq_hyp_2088.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [h_step_hyp_62500]; exact Polynomial.natDegree_map_le.trans (nat_deg_le_of_mvpoly_poly_lem hF))
          h_step_hyp_37196.ne_zero
  have h_step_hyp_4040 : h_eq_hyp_2088.leadingCoeff = h_eq_hyp_2088.coeff d := by rw [Polynomial.leadingCoeff, h_nat_deg_eq_hyp_34]
  have hlift : ∀ i, ∃ ρ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), h_eq_hyp_2088.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine WittSubspaceNs830.witt_coeff_eq_zero_of_poly_lem p h_eq_hyp_2088 (by rw [h_step_hyp_4040]; exact h_step_hyp_37196)
        (r i) ?_ ?_
    · rw [h_witt_hyp_20]; exact h_step_hyp_43046 i
    · rw [h_witt_hyp_20]; exact h_deriv_hyp_14 i
  choose ρ hρ hρr using hlift
  have h_inj_hyp_162 : Function.Injective ρ := fun i j h => h_inj_hyp_218 (by rw [← hρr i, ← hρr j, h])
  have h_ne_zero_hyp_924 : h_eq_hyp_2088 ≠ 0 := fun h => h_step_hyp_37196.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ h_eq_hyp_2088.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map h_inj_hyp_162)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots h_ne_zero_hyp_924).mpr (hρ i)
  have h_card_hyp_16 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : h_eq_hyp_2088.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [h_card_hyp_16, ← h_nat_deg_eq_hyp_34]
    exact Polynomial.card_roots' h_eq_hyp_2088
  have h_le_hyp_9768 : h_eq_hyp_2088 = Polynomial.C (h_eq_hyp_2088.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h_eq_hyp_2088)
        (by rw [hroots, h_card_hyp_16, h_nat_deg_eq_hyp_34])
    rw [hroots, Multiset.map_map, h_step_hyp_4040] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      α = fun i => if i = ⟨0, hd⟩ then h_eq_hyp_2088.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = h_eq_hyp_2088.coeff d := by rw [hα]; exact if_pos hi
      rw [e, h_coeff_eq_hyp_36]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have h_prod_hyp_10 : ∏ i, α i = h_eq_hyp_2088.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have matrixLinearDef_1242 : ∀ i, mvpolyPolyDef_1090 (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [mvpolyPolyDef_1090, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine polynomial_rings_eq_of_mvpoly_poly_lem_380 (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [mvpoly_poly_eq_lem_104, ← h_step_hyp_62500, map_prod]
      simp only [matrixLinearDef_1242]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, h_prod_hyp_10]
      exact h_le_hyp_9768
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (h_inj_hyp_218.ne hij))

end ExplicitBounds.RothTheorem
