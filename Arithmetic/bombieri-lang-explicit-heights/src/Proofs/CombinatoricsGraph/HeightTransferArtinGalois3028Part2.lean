module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field MvPolynomial

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_254 {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem combinatorics_graph_eq_lem_2884 {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem combinatorics_graph_eq_lem_1848 : IsPolynomialRingsEqPred638 := by
  intro G G' hL hS hR E _ g γ _ c f hc hf core_arithmetic_eq_zero_lem_46 matrix_eq_lem_1888
  classical
  have hG := hL.1
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, h_exists_hyp_30, hAB⟩ := hQ E g (Option γ) c f hc matrix_eq_lem_1888 hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, AlgOfSize (G g) E.y ((c ∘ some) l) := fun l => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, Bounded2 (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        AlgOfSize (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, AlgOfSize (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have mvpoly_poly_coeff_eq_lem_106 : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [mvpoly_poly_coeff_eq_lem_106, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, AlgOfSize (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (h_step_hyp_56674 E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [mvpoly_poly_coeff_eq_lem_106, polynomial_rings_eq_of_mvpoly_poly_lem_254]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, h, Polynomial.eval_zero])
    have IsPolyCoeffNatDegLePred6 : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), matrix_linear_eq_of_mvpoly_poly_lem_12, hp0, IsPolyCoeffNatDegLePred6, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have witt_subspace_prop_of_mvpoly_poly_lem_138 := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.core_arithmetic_le_lem_36 g).le.trans (hG.core_arithmetic_le_lem_36 _).le)) hp0
        (IsPolyCoeffNatDegLePred6.trans (hG.core_arithmetic_le_lem_36 _).le) hsize witt_subspace_prop_of_mvpoly_poly_lem_138
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have h_ne_zero_hyp_666 : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero h_exists_hyp_30 core_arithmetic_eq_zero_lem_46
  obtain ⟨polynomial_rings_eq_lem_1446, polynomialRingsDef_784, h_step_hyp_54880, dA, abelianHeightsDef_64, h_step_hyp_56978, submoduleDef_132⟩ := key A hA h_ne_zero_hyp_666
  obtain ⟨pB, mvpolyPolyDef_454, core_arithmetic_eq_lem_8216, h_le_hyp_2858, h_le_hyp_10052, h_step_hyp_54838, polynomialRingsDef_984⟩ := key B hB h_exists_hyp_30
  set x := c none
  set R := polynomial_rings_eq_lem_1446.roots.toFinset ∪ pB.roots.toFinset
  have coeff_ne_zero_of_val_lem : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have witt_subspace_prop_of_mvpoly_poly_lem_138 := (Polynomial.mem_roots h_step_hyp_54880).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, polynomialRingsDef_784] at witt_subspace_prop_of_mvpoly_poly_lem_138
      exact h_ne_zero_hyp_666 witt_subspace_prop_of_mvpoly_poly_lem_138
    · have witt_subspace_prop_of_mvpoly_poly_lem_138 := (Polynomial.mem_roots core_arithmetic_eq_lem_8216).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, mvpolyPolyDef_454] at witt_subspace_prop_of_mvpoly_poly_lem_138
      exact h_exists_hyp_30 witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_card_hyp_132 : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨polynomial_rings_eq_lem_1446.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (polynomial_rings_eq_lem_1446.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq h_exists_hyp_30 (by rw [mul_comm]; exact hAB)
    rw [hf', ← polynomialRingsDef_784, ← mvpolyPolyDef_454, combinatorics_graph_eq_lem_2884 polynomial_rings_eq_lem_1446 x R Finset.subset_union_left,
      combinatorics_graph_eq_lem_2884 pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv polynomial_rings_eq_lem_1446.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (coeff_ne_zero_of_val_lem b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ polynomial_rings_eq_lem_1446.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard polynomial_rings_eq_lem_1446 dA) (hcard pB h_le_hyp_2858)
      _ ≤ G' g := hL.le (hG.log_le_lem_14 (i := 1) le_rfl le_rfl) (by norm_num)
  · have log_height_finrank_log_le_lem_8 : AlgOfSize (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (submoduleDef_132 b (Multiset.mem_toFinset.1 hb)).1
      · exact (polynomialRingsDef_984 b (Multiset.mem_toFinset.1 hb)).1
    exact artin_galois_prop_lem_3028 (hL.le (i := 3) le_rfl (by norm_num)) log_height_finrank_log_le_lem_8
  · have hinv := (h_mem_hyp_2498 E _ _ _ h_le_hyp_10052 h_le_hyp_10052).2.2.2.1
    have hlead := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le abelianHeightsDef_64
    exact artin_galois_prop_lem_3028 (hL.le (i := 4) le_rfl (by norm_num)) (h_mem_hyp_2498 E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem h_step_hyp_56978 (inv_mem h_step_hyp_54838)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (submoduleDef_132 b (Multiset.mem_toFinset.1 hb)).2
    · exact (polynomialRingsDef_984 b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := h_card_hyp_132 polynomial_rings_eq_lem_1446 dA b
    have h2 := h_card_hyp_132 pB h_le_hyp_2858 b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
