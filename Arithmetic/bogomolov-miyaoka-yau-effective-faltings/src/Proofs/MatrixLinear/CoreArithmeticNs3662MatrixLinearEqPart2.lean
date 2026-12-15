import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem matrix_linear_eq_lem_3476 (P : Place k F) (a : F) : P.suppSumProdDef (P.nat_deg_exists_lem a) a := Or.inr le_rfl

private theorem polynomial_rings_eq_lem_1690 (P : Place k F) (m : ℤ) :
    SchemesCurvesNs8.deg_ne_lem (Finsupp.single P m : SchemesCurvesNs8 k F) = m := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

private theorem card_sum_mem_lem_64 [MatrixLinearNs232 k F] (s : Finset (Place k F)) (c : Place k F → ℤ) :
    SchemesCurvesNs8.deg_ne_lem (∑ P ∈ s, Finsupp.single P (c P) : SchemesCurvesNs8 k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [SchemesCurvesNs8.deg_ne_lem]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, SchemesCurvesNs8.witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690, ih]

private theorem sum_mem_lem_34 (s : Finset (Place k F)) (c : Place k F → ℤ) (R : Place k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : SchemesCurvesNs8 k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem matrix_linear_ne_of_disjoint_lem [MatrixLinearNs232 k F] (h_le_hyp_1704 : FinrankStruct84) (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316)
    (hC : ArtinGaloisStruct412) (Q : Place k F) (S T : Finset (Place k F)) (h_lt_hyp_898 : Q ∉ S) (h_step_hyp_55370 : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : Place k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.suppSumProdDef N (u - 1)) ∧ (∀ P ∈ T, P.suppSumProdDef (c P) u) ∧ ∀ P, P ≠ Q → P.suppSumProdDef 0 u := by
  set g : ℤ := (genus k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have val_fld_5594 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set PolynomialRingsStruct336 : SchemesCurvesNs8 k F := Finsupp.single Q m with h_step_hyp_55574
  set IsMvpolyPolyExistsPred176 : SchemesCurvesNs8 k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with h_le_hyp_2784
  set SubmoduleStruct50 : SchemesCurvesNs8 k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with h_step_hyp_57440
  have h_submodule_eq_hyp_14 : ∀ R, PolynomialRingsStruct336 R = if R = Q then m else 0 := by
    intro R
    simp [PolynomialRingsStruct336, Finsupp.single_apply, eq_comm]
  have h_mem_hyp_3828 : ∀ R, IsMvpolyPolyExistsPred176 R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    sum_mem_lem_34 S (fun _ => (N : ℤ)) R
  have h_step_hyp_27566 : ∀ R, SubmoduleStruct50 R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    sum_mem_lem_34 T (fun P => (c P : ℤ)) R
  have h_le_hyp_11004 : ∀ R, 0 ≤ SubmoduleStruct50 R := fun R => by rw [h_step_hyp_27566]; split_ifs <;> simp
  have h_le_hyp_13738 : ∀ R, 0 ≤ IsMvpolyPolyExistsPred176 R := fun R => by rw [h_mem_hyp_3828]; split_ifs <;> simp
  have logSumDef_26 : PolynomialRingsStruct336.deg_ne_lem = m := polynomial_rings_eq_lem_1690 Q m
  have IsZmodEqPred32 : IsMvpolyPolyExistsPred176.deg_ne_lem = K := by
    rw [h_le_hyp_2784, card_sum_mem_lem_64, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have deriv_coeff_nat_deg_le_lem_2 : SubmoduleStruct50.deg_ne_lem = C := card_sum_mem_lem_64 T _
  have linear_recurrence_eq_lem_96 := h_le_hyp_1704 k F PolynomialRingsStruct336 (by rw [logSumDef_26]; linarith)
  have f1 := h_le_hyp_1704 k F (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176) (by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, logSumDef_26, IsZmodEqPred32]; linarith)
  have f2 := h_le_hyp_1704 k F (PolynomialRingsStruct336 - SubmoduleStruct50) (by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, logSumDef_26, deriv_coeff_nat_deg_le_lem_2]; linarith)
  have linear_recurrence_eq_lem_228 := h_le_hyp_1704 k F (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176 - SubmoduleStruct50) (by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, logSumDef_26, IsZmodEqPred32, deriv_coeff_nat_deg_le_lem_2]; linarith)
  rw [logSumDef_26] at linear_recurrence_eq_lem_96
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, logSumDef_26, IsZmodEqPred32] at f1
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, logSumDef_26, deriv_coeff_nat_deg_le_lem_2] at f2
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, logSumDef_26, IsZmodEqPred32, deriv_coeff_nat_deg_le_lem_2] at linear_recurrence_eq_lem_228
  have mvpoly_poly_tot_deg_exists_lem_6 : (0 : ℤ) < Module.finrank k (matrixDef_200 k PolynomialRingsStruct336) := by rw [linear_recurrence_eq_lem_96]; linarith
  have : FiniteDimensional k (matrixDef_200 k PolynomialRingsStruct336) := Module.finite_of_finrank_pos (by exact_mod_cast mvpoly_poly_tot_deg_exists_lem_6)
  have polynomial_rings_eq_lem_2220 : (0 : ℤ) < Module.finrank k (matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176)) := by rw [f1]; linarith
  have : FiniteDimensional k (matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176)) := Module.finite_of_finrank_pos (by exact_mod_cast polynomial_rings_eq_lem_2220)
  have pf2 : (0 : ℤ) < Module.finrank k (matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50)) := by rw [f2]; linarith
  have : FiniteDimensional k (matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176) ⊓ matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50) = matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176 - SubmoduleStruct50) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176 - SubmoduleStruct50) R = (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_step_hyp_27566 R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176 - SubmoduleStruct50) R = (PolynomialRingsStruct336 - SubmoduleStruct50) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_mem_hyp_3828 R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.sum_mem_lem_1812 ?_ (h3 R), fun R => R.sum_mem_lem_1812 ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_le_hyp_11004 R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_le_hyp_13738 R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176)) (matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50))
  rw [hinf] at hsum
  have h_sum_mem_hyp_162 := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at h_sum_mem_hyp_162
  have hle : matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176) ⊔ matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50) ≤ matrixDef_200 k PolynomialRingsStruct336 :=
    sup_le (artin_galois_le_lem_3462 hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_le_hyp_13738 R])
      (artin_galois_le_lem_3462 hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_le_hyp_11004 R])
  have heq : matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176) ⊔ matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50) = matrixDef_200 k PolynomialRingsStruct336 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (matrixDef_200 k (PolynomialRingsStruct336 - IsMvpolyPolyExistsPred176) ⊔ matrixDef_200 k (PolynomialRingsStruct336 - SubmoduleStruct50) : Submodule k F) : ℤ) =
        Module.finrank k (matrixDef_200 k PolynomialRingsStruct336) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ matrixDef_200 k PolynomialRingsStruct336 := by
    refine artin_galois_le_lem_3462 hI (fun R => ?_) (by simpa using matrix_linear_mem_lem_2804 (F := F) hI hC (1 : k))
    rw [h_submodule_eq_hyp_14]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => h_lt_hyp_898 (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.matrix_linear_eq_lem_9004 hM (P.sum_mem_lem_1812 (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_submodule_eq_hyp_14 P, h_mem_hyp_3828 P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => h_step_hyp_55370 (h ▸ hP)
    refine P.sum_mem_lem_1812 (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_submodule_eq_hyp_14 P, h_step_hyp_27566 P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.sum_mem_lem_1812 ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_submodule_eq_hyp_14 P, hPQ, ite_false]
    linarith [h_le_hyp_11004 P]

theorem matrix_linear_eq_lem_7486 : AbsStruct76 → IsArtinGaloisEqPred1730 := by
  intro IsConvexMeasureExistsPred82 _ h_le_hyp_1704 h_step_hyp_45492 hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := h_step_hyp_45492 k F S h n
  have hfin : {P : Place k F | P.nat_deg_exists_lem y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, Place.artin_galois_eq_zero_lem_4]
    · exact IsConvexMeasureExistsPred82 k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have h_mem_hyp_4026 : ∀ P, P ∈ T ↔ P.nat_deg_exists_lem y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.nat_deg_exists_lem y).toNat with hN
  obtain ⟨u, h_step_hyp_39884, h_step_hyp_4510, h_step_hyp_36160⟩ := matrix_linear_ne_of_disjoint_lem h_le_hyp_1704 hI hM hC Q S T hQ
    (fun h_step_hyp_55370 => ((h_mem_hyp_4026 Q).mp h_step_hyp_55370).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((h_mem_hyp_4026 P).mp hP).2.1) N
    (fun P => (-P.nat_deg_exists_lem y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P h_step_hyp_36616 hPQ => ?_⟩
  · have h_eq_zero_hyp_4 : n P - P.nat_deg_exists_lem y ≤ N := by
      have h1 : (n P - P.nat_deg_exists_lem y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.nat_deg_exists_lem y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.nat_deg_exists_lem y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.sum_mem_lem_1812 (by omega) (P.matrix_linear_le_lem_176 hM (matrix_linear_eq_lem_3476 P y) (h_step_hyp_39884 P hP)))
  · by_cases h_step_hyp_56252 : P.nat_deg_exists_lem y < 0
    · have h_step_hyp_50318 : P ∈ T := (h_mem_hyp_4026 P).mpr ⟨h_step_hyp_56252.ne, h_step_hyp_36616, hPQ⟩
      have hc : ((-P.nat_deg_exists_lem y).toNat : ℤ) = -P.nat_deg_exists_lem y := Int.toNat_of_nonneg (by omega)
      have := P.matrix_linear_le_lem_176 hM (matrix_linear_eq_lem_3476 P y) (h_step_hyp_4510 P h_step_hyp_50318)
      exact P.sum_mem_lem_1812 (by simp only [hc]; omega) this
    · have := P.matrix_linear_le_lem_176 hM (Or.inr (not_lt.mp h_step_hyp_56252) : P.suppSumProdDef 0 y) (h_step_hyp_36160 P hPQ)
      simpa using this

end Arithmetic2.CoreArithmeticNs3662
