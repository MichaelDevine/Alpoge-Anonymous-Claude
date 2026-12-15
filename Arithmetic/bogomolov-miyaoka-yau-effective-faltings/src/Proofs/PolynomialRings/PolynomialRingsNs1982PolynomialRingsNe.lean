module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.ArtinGalois.LogCotangentWittSubspaceMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1982
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1280

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem polynomial_rings_prop_lem_1564 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := E) (K := C) D' hE
  have abs_sum_le_lem_246 : v = 0 := hD v fun l => by
    rw [core_arithmetic_eq_lem_15176]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (core_arithmetic_eq_lem_15176 c).trans (hD1 ())
  rw [abs_sum_le_lem_246, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem mvpoly_poly_ne_lem_8 {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    AlgOfSize g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, Bounded2 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : Bounded2 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : Bounded2 (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h2

end PolynomialRingsNs1280

open PolynomialRingsNs1280

theorem mvpoly_poly_exists_of_card_lem_4 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_55074 : CoreArithmeticNs3170 G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, AlgOfSize g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), PolynomialRingsNs1488 (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨polynomial_rings_prop_lem_1564 y hD⟩
  obtain ⟨t, h_step_hyp_46168, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset h_step_hyp_46168).fintype
  choose e he using fun s : t => h_step_hyp_46168 s.2
  have h_inj_hyp_146 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : ArtinGaloisNs758 := ⟨C, Fin a, u, hu⟩
  have sumDef_588 : EB.ConvexMeasureNs1988 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e h_inj_hyp_146
      omega
    · rintro (_ | s)
      · exact mvpoly_poly_ne_lem_8 u i (by omega)
      · change AlgOfSize g u (s : C)
        rw [← he s]
        exact hy _
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro matrix_linear_mem_lem_1702
    refine matrix_linear_mem_lem_1702 ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hG.2.2.1 EB g (Option t) z sumDef_588 h_lin_indep_not_hyp
  have h_le_hyp_13138 : G g ≤ G (G g) := by
    refine h_step_hyp_55074.1 ?_
    have h1 := h_step_hyp_55074.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := ArtinGaloisNs1558.combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686
  have h_step_hyp_28484 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans h_le_hyp_13138), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact h_eq_hyp_9790 (ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_13138 (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      exact hP0 (Polynomial.ext fun k => by rw [core_arithmetic_eq_lem_7230 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_step_hyp_28484]
    exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_step_hyp_28484.symm]
    rw [hcomp, ArtinGaloisNs1558.polynomial_rings_eq_of_mvpoly_poly_lem_666]
    exact h_step_hyp_24646

theorem mvpoly_poly_ne_zero_lem_278 {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : AlgOfSize g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), PolynomialRingsNs1488 g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, ArtinGaloisNs1558.combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686, ?_, ?_⟩
  · refine polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hu (Polynomial.leadingCoeff_ne_zero.2 fun h => h_ne_zero_hyp_280 ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, ArtinGaloisNs1558.polynomial_rings_eq_of_mvpoly_poly_lem_666]
    exact h_step_hyp_24646

end Corollaries.LogCotangent.PolynomialRingsNs1982
