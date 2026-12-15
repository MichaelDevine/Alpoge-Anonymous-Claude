module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private lemma artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, he⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, coeff_ne_zero_of_val_lem, he⟩

private lemma polynomial_rings_prop_lem_1628 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : IsWittSubspaceLePred192 g P T m k f) : IsWittSubspaceLePred192 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => abelian_heights_prop_lem_178 h (halg b),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hg j)⟩, hs.trans h,
    fun i => artin_galois_prop_lem_1126 h (hq i)⟩

private lemma polynomial_rings_prop_lem_1060 {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : CoreArithmeticNs2054 g P m k f) : CoreArithmeticNs2054 g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => artin_galois_prop_lem_1126 h (hu l), hfr⟩

private lemma abs_le_lem_1930 (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma polynomial_rings_eq_zero_lem_228 {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.IsPrimeSpectrumIdealNormIdealLtPred4 y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have IsPolyCoeffNatDegLePred6 : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 j
    rw [hj, IsPolyCoeffNatDegLePred6] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem polynomial_rings_eq_lem_3266 : PolynomialRingsNs1572 := by
  intro hreg G G' hGG' hL g P T m f h_step_hyp_48964 hR hind F _ _ y hy
  obtain ⟨⟨hmono, deriv_coeff_nat_deg_le_lem_6⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hGG'
  have log_height_finrank_log_le_lem_8 : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (abs_le_lem_1930 b).trans (deriv_coeff_nat_deg_le_lem_6 b)
  have coreArithmeticDef_2274 : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (log_height_finrank_log_le_lem_8 b)
  have h_step_hyp_40434 : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (show 2 ≤ 99 by norm_num) b) (core_arithmetic_le_of_exp_norm_lem b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_step_hyp_48964.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := log_height_finrank_log_le_lem_8 (g + d)
    omega
  have h_step_hyp_39358 := polynomial_rings_prop_lem_1060 (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have h_eq_hyp_8708 := polynomial_rings_prop_lem_1628 (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) h_step_hyp_48964
  rcases hL _ P T m f h_eq_hyp_8708 h_step_hyp_39358 hind F y hy with hE | hH
  · exact Or.inl (abelian_heights_prop_lem_178 (le_trans (hmono (by simpa using hg' 0)) (h_step_hyp_40434 g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [polynomial_rings_eq_zero_lem_228 hR.1] at hH
    rw [polynomial_rings_eq_zero_lem_228 hR.1]
    have h_le_hyp_4022 : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (h_step_hyp_40434 _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end Arithmetic2.PolynomialRingsNs264
