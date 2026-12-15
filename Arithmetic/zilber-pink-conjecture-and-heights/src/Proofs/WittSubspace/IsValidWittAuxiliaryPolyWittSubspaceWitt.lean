module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_subspace_prop_of_witt_lem_84 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WittJetPolynomials.WittSubspaceNs716.Z m w) :
    WittJetPolynomials.WittSubspaceNs716.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def wittDef_78 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | WittJetPolynomials.WittSubspaceNs716.Z n w}
  add_mem' hx hy := (WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittDef_46 [CharP S p] : WittJetPolynomials.FilteredRingGrading (WittVector p S) where
  F x := wittDef_78 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := witt_subspace_prop_of_witt_lem_84 (by omega) (WittJetPolynomials.WittSubspaceNs716.Z.mul ha hb)

theorem witt_mono_coeff_eq_lem [CharP S p] : Monotone (wittDef_46 p S).F :=
  fun _ _ hxy _ hw => witt_subspace_prop_of_witt_lem_84 (by omega) hw

theorem coeff_eq_of_witt_lem_100 {n : ℕ} (x y : WittVector p S) (hy : WittJetPolynomials.WittSubspaceNs716.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have IsCoreArithmeticExistsPred526 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WittJetPolynomials.WittSubspaceNs716.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [IsCoreArithmeticExistsPred526, if_neg (not_not.2 hl)]
  have hs := WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [IsCoreArithmeticExistsPred526, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, IsCoreArithmeticExistsPred526, IsCoreArithmeticExistsPred526, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem coeff_sum_mem_of_witt_lem_4 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WittJetPolynomials.WittSubspaceNs716.Z n (f i)) :
    WittJetPolynomials.WittSubspaceNs716.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_eq_of_witt_lem_22 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WittJetPolynomials.WittSubspaceNs716.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem coeff_eq_of_witt_mvpoly_lem_6 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WittJetPolynomials.MatrixLinearNs62.witt_eq_lem_58 j (a i)
  exact WittJetPolynomials.witt_coeff_iff_lem_8.1 h 0 (Nat.zero_le j)

theorem coeff_eq_of_witt_lem_58 (a : WittVector p S) (j : ℕ) :
    WittJetPolynomials.WittSubspaceNs716.Z (j + 1) (a - WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a) ∧ (a - WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a).coeff (j + 1) = a.coeff (j + 1) := by
  have IsCoreArithmeticExistsPred526 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have matrix_linear_mem_lem_1702 : WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [IsCoreArithmeticExistsPred526]
    simp [WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [matrix_linear_mem_lem_1702]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [IsCoreArithmeticExistsPred526, if_neg (by omega)]
  · rw [IsCoreArithmeticExistsPred526, if_pos (by omega)]

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.witt_prime_eq_lem : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceEqPred1476 p := by
  intro p _
  unfold Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceEqPred1476 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittMvpolyPolyStruct26
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittJetPolynomials.MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have IsConvexMeasureExistsPred82 : ∀ i, WittJetPolynomials.WittSubspaceNs716.Z (j + 1) (h i) := fun i => (coeff_eq_of_witt_lem_58 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittDef_46 p S) 0 (j + 1) P.totalDegree t h P witt_mono_coeff_eq_lem
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      witt_subspace_prop_of_witt_lem_84 (by simp) (IsConvexMeasureExistsPred82 i)⟩) le_rfl).2
  have h_step_hyp_20326 : t + h = a := by funext i; simp [hh]
  rw [h_step_hyp_20326] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have h_step_hyp_47912 : WittJetPolynomials.WittSubspaceNs716.Z (j + 2) R := witt_subspace_prop_of_witt_lem_84 (by simp; omega) hT'
  have h_abs_hyp_36 : ∀ i ∈ (Finset.univ : Finset σ), WittJetPolynomials.WittSubspaceNs716.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => witt_subspace_prop_of_witt_lem_84 (by simp) (WittJetPolynomials.WittSubspaceNs716.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (IsConvexMeasureExistsPred82 i))
  have hsum := coeff_sum_mem_of_witt_lem_4 Finset.univ _ (j + 1) h_abs_hyp_36
  have hY := WittJetPolynomials.MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 hsum.1 (witt_subspace_prop_of_witt_lem_84 (by omega) h_step_hyp_47912)
  have coreArithmeticDef_660 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [coreArithmeticDef_660, coeff_eq_of_witt_lem_100 _ _ hY.1, hY.2, hsum.2, h_step_hyp_47912 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eq_of_witt_lem_22 _ _ (IsConvexMeasureExistsPred82 i), ht, coeff_eq_of_witt_mvpoly_lem_6, (coeff_eq_of_witt_lem_58 (a i) j).2]
