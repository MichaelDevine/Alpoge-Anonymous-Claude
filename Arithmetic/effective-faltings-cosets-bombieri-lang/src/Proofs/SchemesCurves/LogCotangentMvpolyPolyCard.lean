module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.ArtinGalois.PolynomialRingsNs2326PolynomialRingsLe
public import Proofs.PolynomialRings.PolynomialRingsNs2326PolynomialRingsEq
public import Proofs.PolynomialRings.PolynomialRingsNs2326PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs2326CardSumNe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs2326

theorem mvpoly_poly_card_prop_lem_4 {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    Bounded2 (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, Bounded2 (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (combinatorics_graph_eq_lem_6106 ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (combinatorics_graph_eq_lem_6106 ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (combinatorics_graph_eq_lem_6106 ι ι 0 0 0 0).2.2.1 a
      have h_abs_hyp_36 := (combinatorics_graph_eq_lem_6106 ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have h_card_eq_hyp_10 := (combinatorics_graph_eq_lem_6106 ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) h_abs_hyp_36
      exact (combinatorics_graph_eq_lem_6106 ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 h_card_eq_hyp_10 ih
  simpa using key Finset.univ

theorem card_sum_prop_lem_2 {G : ℕ → ℕ} (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, AlgOfSize h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    AlgOfSize (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : Bounded2 (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (combinatorics_graph_eq_lem_6106 ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => artin_galois_prop_lem_3028 (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, mvpoly_poly_card_prop_lem_4 s hs, h1, by simp, by simp⟩

end PolynomialRingsNs2326

open PolynomialRingsNs2326 in
theorem schemes_curves_eq_lem_3234 : PolynomialRingsNs2326 := by
  intro G G' matrix_eq_zero_lem_168 hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := matrix_eq_zero_lem_168.1
  have hL := hT.1
  have h_step_hyp_56674 := hL.2.1
  have h_step_hyp_33998 := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : Specialises w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, Bounded2 (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := card_sum_exists_lem_4 hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have h_le_hyp_13138 : g ≤ G g := polynomial_rings_le_lem_804 hG g
  set h_eq_hyp_3186 := G (n * G^[4] g + g + 1 + n) with h_le_hyp_12136
  have hY : ∀ k, AlgOfSize h_eq_hyp_3186 E.y (y k) := fun k =>
    card_sum_prop_lem_2 h_step_hyp_56674 E w (fun i => artin_galois_prop_lem_3028 (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have h_step_hyp_15702 : ∀ (h : ℕ) (u : E.K), AlgOfSize h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded2 ((G (h + h_eq_hyp_3186 + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + h_eq_hyp_3186 + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have sumDef_588 : E.ConvexMeasureNs1988 (h + h_eq_hyp_3186 + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact artin_galois_prop_lem_3028 (by omega) hu
      · exact artin_galois_prop_lem_3028 (by omega) (hY k)
    have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, h_step_hyp_14068, hRb, h_step_hyp_18228⟩ := h_step_hyp_33998 E _ _ _ sumDef_588 h_lin_indep_not_hyp
    obtain ⟨P, hPb, h_val_hyp_196, h_step_hyp_19068, h_step_hyp_53224⟩ := mvpoly_poly_eq_zero_lem_284 y hind u hui hRb h_step_hyp_14068 h_step_hyp_18228
    obtain ⟨s, hs, hsr⟩ := h_step_hyp_53224 L' y'
    exact ⟨P, hPb, h_val_hyp_196, h_step_hyp_19068, s, hs, hsr⟩
  have h_step_hyp_46074 : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + h_eq_hyp_3186 + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, h_val_hyp_196, -, s, hs, hsr⟩ := h_step_hyp_15702 g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, h_val_hyp_196, s, hs, hsr⟩
  choose CoreArithmeticNs3006 hPc sc mvpoly_poly_supp_mem_lem_114 h_step_hyp_26624 using h_step_hyp_46074
  set WittSubspaceWeightNs10 := G (g + h_eq_hyp_3186 + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => Specialises (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have h_mem_hyp_2668 : ∀ v, Spec v → v ∈ S := fun v core_arithmetic_eq_lem_15176 => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => h_step_hyp_26624 i (v i) ?_, core_arithmetic_eq_lem_15176⟩
    have h_eq_hyp_9734 : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have h_eq_hyp_3864 : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have h_eq_hyp_9790 := core_arithmetic_eq_lem_15176 (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (CoreArithmeticNs3006 i))
      (by rw [aeval_rename, h_eq_hyp_9734]; exact hPc i)
    rw [aeval_rename, h_eq_hyp_3864] at h_eq_hyp_9790
    exact h_eq_hyp_9790
  have h_card_le_hyp_104 : S.card ≤ WittSubspaceWeightNs10 ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => mvpoly_poly_supp_mem_lem_114 i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have coeff_ne_zero_of_val_lem : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
  obtain ⟨t, ht, htS⟩ := card_sum_ne_zero_lem _ coeff_ne_zero_of_val_lem
  have val_prod_le_lem_4 : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * WittSubspaceWeightNs10) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ WittSubspaceWeightNs10 ^ n := h_card_le_hyp_104
      _ ≤ (2 ^ WittSubspaceWeightNs10) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * WittSubspaceWeightNs10) := by rw [← pow_mul, mul_comm]
  set MatrixLinearSizeNs : ι → ℤ := fun i => (t i : ℤ) with h_step_hyp_18114
  set u : E.K := ∑ i, (MatrixLinearSizeNs i : E.K) * w i with h_step_hyp_27284
  have hu : AlgOfSize (G (n * WittSubspaceWeightNs10 + g + 1 + n)) E.y u :=
    card_sum_prop_lem_2 h_step_hyp_56674 E w (fun i => artin_galois_prop_lem_3028 (Nat.le_add_left _ _) (hw.2.2 i)) MatrixLinearSizeNs
      (fun i => (val_prod_le_lem_4 i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (MatrixLinearSizeNs i)).mul (hint i)
  obtain ⟨P, hPb, h_val_hyp_196, h_step_hyp_19068, -⟩ := h_step_hyp_15702 _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (MatrixLinearSizeNs i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have h_step_hyp_10708 : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have h_ne_zero_hyp_1302 : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (MatrixLinearSizeNs i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have h_weighted_homog_hyp_4 : aeval w (aeval F P) = 0 := by rw [hcomp, h_step_hyp_10708]; exact h_val_hyp_196
  have h_step_hyp_32836 : Bounded2 (G' g) (aeval F P) := by
    have hF : ∀ o, Bounded2 (n * WittSubspaceWeightNs10 + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (combinatorics_graph_eq_lem_6106 ι ι _ _ (F none) 0).1 ?_ (mvpoly_poly_card_prop_lem_4 MatrixLinearSizeNs val_prod_le_lem_4)
        rw [← hn]
        have := Nat.le_add_right (n * WittSubspaceWeightNs10) (n * G^[4] g)
        omega
      · refine (combinatorics_graph_eq_lem_6106 ι ι _ _ (F (some k)) 0).1 ?_ (mvpoly_poly_card_prop_lem_4 (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * WittSubspaceWeightNs10)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_hyp_23690, -⟩ :=
      combinatorics_graph_eq_lem_6106 (Option (Fin r)) ι ((G (G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 + G g + 1) + 2) ^ (r + 3))
        (n * WittSubspaceWeightNs10 + n * G^[4] g + g + 1 + n) P P
    refine (combinatorics_graph_eq_lem_6106 ι ι _ _ (aeval F P) 0).1 ?_ (h_step_hyp_23690 hPb F hF)
    obtain ⟨hlt, -, -, hmono, polynomial_rings_eq_lem_148, -, -, -, h_step_hyp_53004, -, -⟩ := core_arithmetic_eq_lem_4820 G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (polynomial_rings_eq_lem_148 i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (polynomial_rings_eq_lem_148 i g a b ha hb).2.1
    have PolynomialRingsNs922 : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (polynomial_rings_eq_lem_148 i g a b ha hb).2.2.1
    have MatrixLinearNs1836 : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (polynomial_rings_eq_lem_148 i g a a ha ha).2.2.2.2.2
    have combinatoricsGraphDef_634 : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have IsAbelianHeightsLePred24 : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans combinatoricsGraphDef_634) hi
    have h_le_hyp_6604 : g ≤ G^[0] g := le_rfl
    have h_le_hyp_354 : n ≤ G^[0] g := hw.2.1
    have h_le_hyp_9378 : G g ≤ G^[1] g := le_rfl
    have h_le_hyp_13618 : r ≤ G^[1] g := hr
    have core_arithmetic_le_lem_6338 : n * G^[4] g ≤ G^[5] g := M 4 (up h_le_hyp_354 (by norm_num)) le_rfl
    have core_arithmetic_le_lem_4034 : n * G^[4] g + g ≤ G^[6] g := A 5 core_arithmetic_le_lem_6338 (up h_le_hyp_6604 (by norm_num))
    have core_arithmetic_le_lem_1406 : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 core_arithmetic_le_lem_4034 (IsAbelianHeightsLePred24 1 (by norm_num) 6 (by norm_num))
    have h_dvd_hyp_108 : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 core_arithmetic_le_lem_1406 (up h_le_hyp_354 (by norm_num))
    have val_fld_2586 : h_eq_hyp_3186 ≤ G^[9] g := MatrixLinearNs1836 8 h_dvd_hyp_108
    have val_fld_3346 : g + h_eq_hyp_3186 ≤ G^[10] g := A 9 (up h_le_hyp_6604 (by norm_num)) val_fld_2586
    have val_fld_5530 : g + h_eq_hyp_3186 + G g ≤ G^[11] g := A 10 val_fld_3346 (up h_le_hyp_9378 (by norm_num))
    have complex_analytic_eq_lem_634 : g + h_eq_hyp_3186 + G g + 1 ≤ G^[12] g := A 11 val_fld_5530 (IsAbelianHeightsLePred24 1 (by norm_num) 11 (by norm_num))
    have h_le_hyp_12252 : WittSubspaceWeightNs10 ≤ G^[13] g := MatrixLinearNs1836 12 complex_analytic_eq_lem_634
    have h_le_hyp_5838 : n * WittSubspaceWeightNs10 ≤ G^[14] g := M 13 (up h_le_hyp_354 (by norm_num)) h_le_hyp_12252
    have abs_subset_lem : n * WittSubspaceWeightNs10 + g ≤ G^[15] g := A 14 h_le_hyp_5838 (up h_le_hyp_6604 (by norm_num))
    have h_le_hyp_3640 : n * WittSubspaceWeightNs10 + g + 1 ≤ G^[16] g := A 15 abs_subset_lem (IsAbelianHeightsLePred24 1 (by norm_num) 15 (by norm_num))
    have h_le_hyp_11934 : n * WittSubspaceWeightNs10 + g + 1 + n ≤ G^[17] g := A 16 h_le_hyp_3640 (up h_le_hyp_354 (by norm_num))
    have h_eq_hyp_106 : G (n * WittSubspaceWeightNs10 + g + 1 + n) ≤ G^[18] g := MatrixLinearNs1836 17 h_le_hyp_11934
    have h_step_hyp_25632 : G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 ≤ G^[19] g := A 18 h_eq_hyp_106 (up val_fld_2586 (by norm_num))
    have h_step_hyp_27506 : G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 + G g ≤ G^[20] g := A 19 h_step_hyp_25632 (up h_le_hyp_9378 (by norm_num))
    have h_step_hyp_18542 : G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 + G g + 1 ≤ G^[21] g := A 20 h_step_hyp_27506 (IsAbelianHeightsLePred24 1 (by norm_num) 20 (by norm_num))
    have h_step_hyp_17930 : G (G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 + G g + 1) ≤ G^[22] g := MatrixLinearNs1836 21 h_step_hyp_18542
    have l23 : G (G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 + G g + 1) + 2 ≤ G^[23] g :=
      A 22 h_step_hyp_17930 (IsAbelianHeightsLePred24 2 (by norm_num) 22 (by norm_num))
    have h_le_hyp_13182 : r + 3 ≤ G^[23] g := up (A 1 h_le_hyp_13618 (IsAbelianHeightsLePred24 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have h_le_hyp_3398 : (G (G (n * WittSubspaceWeightNs10 + g + 1 + n) + h_eq_hyp_3186 + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g := PolynomialRingsNs922 23 l23 h_le_hyp_13182
    have h_step_hyp_21786 : n * WittSubspaceWeightNs10 + n * G^[4] g ≤ G^[15] g := A 14 h_le_hyp_5838 (up core_arithmetic_le_lem_6338 (by norm_num))
    have h_eq_hyp_1166 : n * WittSubspaceWeightNs10 + n * G^[4] g + g ≤ G^[16] g := A 15 h_step_hyp_21786 (up h_le_hyp_6604 (by norm_num))
    have h_step_hyp_22492 : n * WittSubspaceWeightNs10 + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 h_eq_hyp_1166 (IsAbelianHeightsLePred24 1 (by norm_num) 16 (by norm_num))
    have h_step_hyp_58370 : n * WittSubspaceWeightNs10 + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 h_step_hyp_22492 (up h_le_hyp_354 (by norm_num))
    have h_eq_hyp_4762 := M 24 h_le_hyp_3398 (up h_step_hyp_58370 (by norm_num))
    have h_eq_hyp_7266 := A 25 (up h_le_hyp_3398 (by norm_num)) h_eq_hyp_4762
    calc _ ≤ G^[26] g := h_eq_hyp_7266
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ jump G g := by simpa using h_step_hyp_53004 1 (by norm_num) g
      _ ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g
  have hhx := hx' _ h_step_hyp_32836 h_weighted_homog_hyp_4
  rw [← AlgHom.comp_apply, comp_aeval, h_ne_zero_hyp_1302] at hhx
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvt⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_224 y hind w hint MatrixLinearSizeNs (P.map (Int.castRingHom ℚ))
    (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_30]; exact h_val_hyp_196) h_step_hyp_19068 y' _ (by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_30]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (h_mem_hyp_2668 v core_arithmetic_eq_lem_15176)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [MatrixLinearSizeNs] using hvt

end Corollaries.LogCotangent
