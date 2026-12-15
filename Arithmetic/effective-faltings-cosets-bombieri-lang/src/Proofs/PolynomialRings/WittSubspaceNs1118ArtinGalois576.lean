module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.PolynomialRings.WittSubspaceNormsNsArtinGalois278

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.WittSubspaceNs1118
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs
open MvPolynomial

def artinGaloisDef_576 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : ArtinGaloisNs758 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (1 : K) := by
  classical
  have coeff_ne_zero_of_val_lem : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right coeff_ne_zero_of_val_lem.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair coeff_ne_zero_of_val_lem, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem polynomial_rings_prop_lem_290 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => artin_galois_prop_lem_278 h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem core_arithmetic_le_lem_104 {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hP : IsWittSubspaceLePred70 g P T) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) (hs : s ≤ g)
    (ht : ∀ j, AlgOfSize g (P.x ∘ T) (t j)) (hb : AlgOfSize g (P.x ∘ T) b) :
    (artinGaloisDef_576 P T hP.2.1).ConvexMeasureNs1988 (G^[3] g) t ∧
      (artinGaloisDef_576 P T hP.2.1).ConvexMeasureNs1988 (G^[3] g) (fun I : Fin P.n → Fin s => b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ AlgOfSize (G' g) (P.x ∘ T) b ∧
      (∀ j, AlgOfSize (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, AlgOfSize (G' g) (P.x ∘ T) (shift t I S i)) ∧
        AlgOfSize (G' g) (P.x ∘ T) (matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (t ∘ I)) ∧
        AlgOfSize (G' g) (P.x ∘ T) (P.matrixDetDef_90 (shift t I S)) := by
  classical
  have h_step_hyp_58940 := hG.1
  have hn : P.n ≤ g := WittSubspaceNormsNs.polynomial_rings_le_lem_598 hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, g ≤ G^[i] g := fun i => h_step_hyp_58940.core_arithmetic_le_lem_262 i g
  set E := artinGaloisDef_576 P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have sumDef_588 : ∀ l, E.ConvexMeasureNs1988 g fun i => P.deriv_sum_eq_of_coeff_lem l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change AlgOfSize g (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact polynomial_rings_prop_lem_778 _ hg
    · exact matrix_linear_le_lem_1434 _ hg
  have h_step_hyp_5298 : ∀ I : Fin P.n → Fin s, AlgOfSize (G^[2] g) (P.x ∘ T) (matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (mvpoly_poly_ideal_exists_lem_42 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.deriv_sum_eq_of_coeff_lem l) (t (I i)) (sumDef_588 l) (ht (I i))
  have h_step_hyp_54900 : ∀ I : Fin P.n → Fin s, AlgOfSize (G^[3] g) (P.x ∘ T) (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (artin_galois_prop_lem_278 (mvpoly_poly_ideal_exists_lem_42 2) hb) (h_step_hyp_5298 I)).2.1
  have hshift : ∀ I S i, AlgOfSize (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (polynomial_rings_prop_lem_778 _ hg) (ht (I i))).1
    · exact artin_galois_prop_lem_278 (mvpoly_poly_ideal_exists_lem_42 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (mvpoly_poly_ideal_exists_lem_42 3), by rw [Fintype.card_fin]; exact hs.trans (mvpoly_poly_ideal_exists_lem_42 3),
    fun j => artin_galois_prop_lem_278 (mvpoly_poly_ideal_exists_lem_42 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (mvpoly_poly_ideal_exists_lem_42 3), ?_, h_step_hyp_54900⟩, ?_,
    artin_galois_prop_lem_278 (hlift (mvpoly_poly_ideal_exists_lem_42 0) (by norm_num)) hb, fun j => artin_galois_prop_lem_278 (hlift (mvpoly_poly_ideal_exists_lem_42 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => artin_galois_prop_lem_278 (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact h_step_hyp_58940.up (h_step_hyp_58940.artin_galois_le_of_nat_deg_lem (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      h_step_hyp_58940.tensor_liouville_le_lem_8 (i := 1) (by have := h_step_hyp_58940.core_arithmetic_le_lem_36 g; simp only [Function.iterate_one]; omega) (mvpoly_poly_ideal_exists_lem_42 1)
    exact hlift (h_step_hyp_58940.log_le_lem_14 h4 (h_step_hyp_58940.up h2 (by norm_num))) (by norm_num)
  · exact artin_galois_prop_lem_278 (hlift le_rfl (by norm_num)) (h_step_hyp_5298 I)
  · have h := (WittSubspaceNormsNs.witt_subspace_prop_lem_544 h_step_hyp_58940 hS (polynomial_rings_prop_lem_290 (mvpoly_poly_ideal_exists_lem_42 1) hP) hD
      (artin_galois_prop_lem_278 (mvpoly_poly_ideal_exists_lem_42 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact artin_galois_prop_lem_278 (hlift le_rfl (by norm_num)) h

end Arithmetic2.CompleteVarieties.WittSubspaceNs1118
