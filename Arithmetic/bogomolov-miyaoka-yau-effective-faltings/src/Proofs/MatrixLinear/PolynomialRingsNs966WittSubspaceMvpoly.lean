import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs2272

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem artin_galois_prop_lem_3028 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_1888 {d : ℕ} (X : ConvexMeasureNs2086 d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.ConvexMeasureNs1988 s e) :
    X.ConvexMeasureNs1988 s' e := by
  unfold ConvexMeasureNs2086.ConvexMeasureNs1988 at *
  exact ⟨he.1.trans h, fun i => artin_galois_prop_lem_3028 h (he.2 i)⟩

theorem matrix_linear_prop_lem_900 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : ArtinGaloisNs30 s τ O) : ArtinGaloisNs30 s' τ O := by
  unfold ArtinGaloisNs30 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => artin_galois_prop_lem_3028 h (hs i), hu⟩

theorem matrix_linear_prop_lem_1454 {d : ℕ} (X : ConvexMeasureNs2086 d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.ArtinGaloisNs3030 s b S) : X.ArtinGaloisNs3030 s' b S := by
  unfold ConvexMeasureNs2086.ArtinGaloisNs3030 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, matrix_linear_prop_lem_900 h hO, artin_galois_prop_lem_3028 h hl, hbl, hS⟩

theorem matrix_linear_ne_zero_lem_746 {d : ℕ} (X : ConvexMeasureNs2086 d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem inj_le_lem_42 {d : ℕ} (X : ConvexMeasureNs2086 d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem val_eq_lem_466 {d : ℕ} (X : ConvexMeasureNs2086 d) {O : ValuationSubring X.K} (hO : X.CoreArithmeticNs3170 O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold ConvexMeasureNs2086.CoreArithmeticNs3170 at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply matrix_linear_ne_zero_lem_746 X i
    simp [ConvexMeasureNs2086.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem mvpoly_poly_eq_lem_2284 {d : ℕ} (X : ConvexMeasureNs2086 d) (i : Fin X.n) : AlgOfSize 2 X.τ (X.τ i) := by
  unfold AlgOfSize Exceptional
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (combinatorics_graph_eq_lem_6106 (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (combinatorics_graph_eq_lem_6106 (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (combinatorics_graph_eq_lem_6106 (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem prod_eq_lem_224 {d s : ℕ} (X : ConvexMeasureNs2086 d) (hy : X.ConvexMeasureNs1988 s X.y) : X.ConvexMeasureNs1988 s X.τ := by
  unfold ConvexMeasureNs2086.ConvexMeasureNs1988 at *
  exact ⟨(inj_le_lem_42 X).trans hy.1, fun i => artin_galois_prop_lem_3028 (by omega) (mvpoly_poly_eq_lem_2284 X i)⟩

theorem matrix_prod_eq_lem_8 {d : ℕ} (X : ConvexMeasureNs2086 d) : matrixLinearDef_1496 X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold matrixLinearDef_1496
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem val_eq_lem_424 {d : ℕ} (X : ConvexMeasureNs2086 d) {O : ValuationSubring X.K} (hO : X.CoreArithmeticNs3170 O) :
    O.valuation (matrixLinearDef_1496 X.D X.τ) = 1 := by
  rw [matrix_prod_eq_lem_8, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, val_eq_lem_466 X hO i, inv_one]

theorem abelian_heights_le_lem_826 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (nat_deg_lt_fld_2 : π ≠ 0)
    (h_step_hyp_15080 : O.valuation π ≤ 1) (h_step_hyp_24270 : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have h_step_hyp_53030 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_lt_hyp_894 : ρ ≠ 0 := div_ne_zero ha ha'
  have h_le_hyp_10326 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_step_hyp_53030, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [h_step_hyp_53030, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, h_lt_hyp_894, h_le_hyp_10326.le, h_le_hyp_10326, ?_⟩
    have deriv_coeff_nat_deg_le_lem_6 : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_24270 (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end MatrixLinearNs2272

open MatrixLinearNs2272 in
theorem MatrixLinearNs2272 : IsPolynomialRingsEqPred98 := by
  intro G G' matrix_eq_zero_lem_168 hR s d L m X b O hy hL h_le_hyp_1048 hms hb hO
  have hG := matrix_eq_zero_lem_168.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.core_arithmetic_le_lem_2330 hk le_rfl).trans ((hG.core_arithmetic_le_lem_3712 (h_le_hyp_1048.trans (hG.core_arithmetic_le_lem_262 99 s))).trans
      (by simpa using matrix_eq_zero_lem_168.2 s))
  have key : ∀ k ≤ L, X.IsValExistsPred84 O L m b ∨ X.ArtinGaloisNs3030 (G' s) b {f | X.IsForm m f} ∨
      ∃ u : Fin X.n → X.K, X.ConvexMeasureNs1988 (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        matrixLinearDef_1496 X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * matrixLinearDef_1496 X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have core_arithmetic_eq_lem_15176 := val_eq_lem_424 X hO
      refine Or.inr (Or.inr ⟨X.τ, prod_eq_lem_224 X hy, val_eq_lem_466 X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, core_arithmetic_eq_lem_15176]⟩)
      intro h
      rw [h, map_zero] at core_arithmetic_eq_lem_15176
      exact zero_ne_one core_arithmetic_eq_lem_15176
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_24270, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.core_arithmetic_le_lem_262 k s
      rcases hR (G^[k] s) d m X b O u (artin_galois_prop_lem_1888 X hsk hy) (hms.trans hsk) (artin_galois_prop_lem_3028 hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', h_step_hyp_16400, hlt⟩ | hsep
      · left
        unfold ConvexMeasureNs2086.IsValExistsPred84
        exact ⟨u, hu1, Or.inl hle⟩
      · have h_ne_zero_hyp_660 : matrixLinearDef_1496 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := abelian_heights_le_lem_826 nat_deg_lt_fld_2 h_step_hyp_15080 h_step_hyp_24270 hπ h_ne_zero_hyp_660 hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_step_hyp_16400, h_ne_zero_hyp_660, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (matrix_linear_prop_lem_1454 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, nat_deg_lt_fld_2, -, h_step_hyp_24270, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold ConvexMeasureNs2086.IsValExistsPred84
    exact ⟨u, hu1, Or.inr ⟨π, nat_deg_lt_fld_2, h_step_hyp_24270 hL, hπ⟩⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs966
