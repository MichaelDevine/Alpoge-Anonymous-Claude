module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.PolynomialRings.Algebraic2IntegralPolynomialRingsExists
public import Proofs.PolynomialRings.Algebraic2SizeArtinGalois3028

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.PolynomialRingsNs264
open Arithmetic2.PolynomialRingsNs858.Algebraic2

theorem polynomial_rings_eq_lem_5924 : PolynomialRingsNs2308 := by
  intro h_step_hyp_59630 G G' hlift witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 polynomialRingsDef_804 E O g γ ι _ c ξ R hO hc hR
  have hG := hlift.1
  have up : ∀ {i : ℕ} {z : E.K}, i ≤ 99 → AlgOfSize (G^[i] g) E.y z → AlgOfSize (G' g) E.y z :=
    fun hi hz => artin_galois_prop_lem_3028 (hlift.le le_rfl hi) hz
  have coef : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {i : ℕ} {a : E.K}, i ≤ 98 →
      a ∈ gen c → AlgOfSize (G^[i] g) E.y a → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := by
    intro D hD i a hi ha log_height_finrank_log_le_lem_8
    have hinv : AlgOfSize (G^[i + 1] g) E.y a⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ a a log_height_finrank_log_le_lem_8 log_height_finrank_log_le_lem_8).2.2.2.1
    refine ⟨?_, (hR.2.2.2 D hD).2 a ha (up (by omega) log_height_finrank_log_le_lem_8)⟩
    rcases O.mem_or_inv_mem a with h | h
    · exact Or.inl (hR.2.2.1 a ha (up (by omega) log_height_finrank_log_le_lem_8) h)
    · exact Or.inr (hR.2.2.1 a⁻¹ (inv_mem ha) (up (by omega) hinv) h)
  have diff_on_diff_exists_lem_8 : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : E.K,
      IsAlgebraic (gen c) x → AlgOfSize g E.y x → IsIntegral R (D x / x) := by
    intro D hD x hxa log_height_finrank_log_le_lem_8
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact isIntegral_zero
    have hxi := hxa.isIntegral
    obtain ⟨IsPolyCoeffNatDegLePred6, hPc⟩ := polynomialRingsDef_804 E g γ c x hc log_height_finrank_log_le_lem_8 hxa
    set p := (minpoly (gen c) x).map (algebraMap (gen c) E.K) with h_step_hyp_616
    have hpx : p.eval x = 0 := by rw [h_step_hyp_616, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    have hpd : p.derivative.eval x = Polynomial.aeval x (minpoly (gen c) x).derivative := by
      rw [h_step_hyp_616, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact (minpoly.irreducible hxi).separable.aeval_derivative_ne_zero (minpoly.aeval _ x)
    have h_ne_zero_hyp_1696 : x * p.derivative.eval x ≠ 0 := mul_ne_zero hx hd
    have h_step_hyp_45220 : AlgOfSize (G^[3] g) E.y (x * p.derivative.eval x)⁻¹ := by
      have hle : p.natDegree ≤ G g := by rw [h_step_hyp_616, Polynomial.natDegree_map]; exact IsPolyCoeffNatDegLePred6
      have h2 : G^[2] g = G (G g) := rfl
      have h_eq_hyp_6070 : 2 * (G g + 2) ≤ G^[2] g := by
        have h4 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h2]
        nlinarith [hG.2 (G g)]
      have hw : ∀ l, AlgOfSize (G^[2] g) E.y ((fun o : Option ℕ => o.elim x p.coeff) l) := by
        rintro (_ | n)
        · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 2 g) log_height_finrank_log_le_lem_8
        · refine artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) ?_
          show AlgOfSize (G^[1] g) E.y (((minpoly (gen c) x).map (algebraMap (gen c) E.K)).coeff n)
          rw [Polynomial.coeff_map]
          exact hPc n
      rw [Function.iterate_succ_apply']
      refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[2] g) (Option ℕ)).1 _ _ hw
        ⟨1, IsMvpolyPolySuppLePred (p.natDegree + 1), ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
      · rw [← C_1, C_apply, mvpoly_poly_supp_eq_zero_lem_20]
        exact Nat.one_le_two_pow
      · obtain ⟨h1, h3⟩ := supp_coeff_tot_deg_le_lem (p.natDegree + 1)
        refine ⟨h1.trans (by omega), h3.trans ?_⟩
        calc (p.natDegree + 1) * (p.natDegree + 1) ≤ 2 ^ (p.natDegree + 1) * 2 ^ (p.natDegree + 1) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
          _ = 2 ^ (p.natDegree + 1 + (p.natDegree + 1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ G^[2] g := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [deriv_coeff_eq_of_poly_lem]
        exact h_ne_zero_hyp_1696
      · rw [deriv_coeff_eq_of_poly_lem, map_one, mul_inv_cancel₀ h_ne_zero_hyp_1696]
    have h_step_hyp_29948 : IsAlgebraic (gen c) (x * p.derivative.eval x)⁻¹ := by
      refine IsAlgebraic.inv ?_
      have hmem : x * p.derivative.eval x ∈ Algebra.adjoin (gen c) {x} := by
        rw [hpd]
        exact mul_mem (Algebra.subset_adjoin rfl) (Polynomial.aeval_mem_adjoin_singleton _ _)
      exact (IsIntegral.of_mem_of_fg _ hxi.fg_adjoin_singleton _ hmem).isAlgebraic
    obtain ⟨-, matrix_linear_eq_lem_12664⟩ := polynomialRingsDef_804 E (G^[3] g) γ c _
      ⟨hc.1.trans (hG.core_arithmetic_le_lem_262 3 g), hc.2.1.trans (hG.core_arithmetic_le_lem_262 3 g),
        fun l => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 3 g) (hc.2.2 l)⟩ h_step_hyp_45220 h_step_hyp_29948
    set q := (minpoly (gen c) (x * p.derivative.eval x)⁻¹).map (algebraMap (gen c) E.K) with h_step_hyp_38540
    have h_ideal_hyp_46 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by
      rw [h_step_hyp_38540, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    refine polynomial_rings_prop_of_poly_deriv_lem D h_step_hyp_59630 hR.1 (hR.2.2.2 D hD).1 ((minpoly.monic hxi).map _)
      ((minpoly.monic h_step_hyp_29948.isIntegral).map _) ?_ hx hpx hd h_ideal_hyp_46
    rintro a (ha | ha)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 1) (by norm_num) (SetLike.coe_mem _) (hPc n)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 4) (by norm_num) (SetLike.coe_mem _) (matrix_linear_eq_lem_12664 n)
  have hfin : {x | IsAlgebraic (gen c) x ∧ AlgOfSize g E.y x ∧ x ∈ O}.Finite :=
    (combinatorics_graph_eq_lem_5172 E g hc.1).1.subset fun x hx => hx.2.1
  set T := hfin.toFinset
  have hT : ∀ x, x ∈ (T : Set E.K) ↔ IsAlgebraic (gen c) x ∧ AlgOfSize g E.y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ E.K := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set E.K) = Algebra.adjoin ℚ ((R : Set E.K) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set E.K), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs log_height_finrank_log_le_lem_8 h_eq_hyp_2826 => le_sup_right (a := R) (Algebra.subset_adjoin ((hT s).2 ⟨hs, log_height_finrank_log_le_lem_8, h_eq_hyp_2826⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs log_height_finrank_log_le_lem_8 => polynomial_rings_exists_lem_536 le_sup_left (diff_on_diff_exists_lem_8 D hD s hs log_height_finrank_log_le_lem_8)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun t ht => ((hT t).1 ht).2.2) :
      R ⊔ Algebra.adjoin ℚ (T : Set E.K) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact polynomial_rings_exists_lem_536 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hra, hrs, -⟩ := (hT r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (polynomial_rings_prop_lem_1866 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (polynomial_rings_exists_lem_536 le_sup_left (diff_on_diff_exists_lem_8 D hD r hra hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
      rw [map_add]
      exact hu.add core_arithmetic_eq_lem_15176
    | mul u v hu' hv' hu core_arithmetic_eq_lem_15176 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((polynomial_rings_prop_lem_1866 hu').mul core_arithmetic_eq_lem_15176).add ((polynomial_rings_prop_lem_1866 hv').mul hu)

end Arithmetic2.PolynomialRingsNs858
