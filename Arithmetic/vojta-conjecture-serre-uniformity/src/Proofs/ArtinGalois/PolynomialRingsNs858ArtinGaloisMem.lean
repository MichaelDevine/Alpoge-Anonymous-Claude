module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings134
public import Proofs.MatrixLinear.MatrixLinearNs2526FieldMatrixLinearIff

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.PolynomialRingsNs264

namespace ArtinGaloisNs12

variable {K : Type} [Field K] [CharZero K]

theorem artin_galois_mem_lem_1300 (O : ValuationSubring K) (R : Subalgebra ℚ K) (h_step_hyp_18912 : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => h_step_hyp_18912 r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem polynomial_rings_exists_lem_536 {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem polynomial_rings_prop_lem_1866 {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem artin_galois_eq_lem_5038 (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem matrix_linear_mem_lem_926 (h_step_hyp_37534 : PolynomialRingsStruct314 fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (h_step_hyp_45850 : R.FG) (h_step_hyp_18912 : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (h_step_hyp_11556 : h ∈ R) (h_eq_hyp_198 : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (h_lt_hyp_96 : s ∈ R) (h_mem_hyp_418 : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have h_mvpoly_poly_ne_zero_hyp_22 : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have h_eq_hyp_2588 : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let h_step_hyp_17882 : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => h_step_hyp_18912 _ (R.algebraMap_mem q) }
  have h_mem_hyp_4194 : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ h_step_hyp_17882 := by
      refine sup_le (fun x hx => h_step_hyp_18912 x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have h_step_hyp_18332 : R'.FG := by
    refine h_step_hyp_45850.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have h_mem_hyp_2924 : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨polynomial_rings_prop_lem_1866 (h_eq_hyp_2588 hx), polynomial_rings_exists_lem_536 h_eq_hyp_2588 (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti matrix_linear_exists_lem_1318
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((polynomial_rings_exists_lem_536 h_eq_hyp_2588 (hF t ht)).mul
            ((polynomial_rings_prop_lem_1866 hti).mul (polynomial_rings_prop_lem_1866 hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨polynomial_rings_prop_lem_1866 hinv.1, key _ h_lt_hyp_96 hinv.1 hs0⟩
        · exact ⟨polynomial_rings_prop_lem_1866 hinv.2, key _ h_mem_hyp_418 hinv.2 h_mvpoly_poly_ne_zero_hyp_22⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (polynomial_rings_mem_lem_240 R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := h_eq_hyp_2588 (R.mul_mem h_lt_hyp_96 (R.pow_mem h_step_hyp_11556 N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), h_eq_hyp_2588 ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have h_step_hyp_59630 : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', artin_galois_eq_lem_5038 F hu hs0 h_mvpoly_poly_ne_zero_hyp_22 hP]
    have hPR : h ^ N ∈ R := R.pow_mem h_step_hyp_11556 N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((polynomial_rings_exists_lem_536 h_eq_hyp_2588 (hF _ ha)).mul (polynomial_rings_prop_lem_1866 (h_eq_hyp_2588 ha'))).mul
        (polynomial_rings_prop_lem_1866 hinv.1)).mul (polynomial_rings_prop_lem_1866 hinv.2)
    · exact (polynomial_rings_prop_lem_1866 (h_eq_hyp_2588 (R.pow_mem hPR 2))).mul
        ((polynomial_rings_exists_lem_536 h_eq_hyp_2588 (hF _ h_lt_hyp_96)).mul (polynomial_rings_prop_lem_1866 hinv.1))
    · exact (polynomial_rings_prop_lem_1866 (h_eq_hyp_2588 hPR)).mul (polynomial_rings_exists_lem_536 h_eq_hyp_2588 (hF _ hPR))
  have := h_step_hyp_37534 K R' F h u (2 * N) trivial h_step_hyp_18332 h_mem_hyp_2924 (h_eq_hyp_2588 h_step_hyp_11556) hh (polynomial_rings_exists_lem_536 h_eq_hyp_2588 h_eq_hyp_198) halg h_step_hyp_59630
  exact artin_galois_mem_lem_1300 O R' h_mem_hyp_4194 this

end ArtinGaloisNs12

open Arithmetic2.PolynomialRingsNs858.ArtinGaloisNs12 in
theorem artin_galois_eq_lem_7318 : IsPolynomialRingsEqPred1278 := by
  classical
  intro dual ext h_step_hyp_37534 G h_step_hyp_54146 E _ O g A h u s s' N D h_step_hyp_388 hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, h_step_hyp_63358, h_step_hyp_45850, h_step_hyp_18912, h_mem_hyp_2030, h_step_hyp_38532⟩ := h_step_hyp_54146 E O g h_step_hyp_388 hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨complexAnalyticDef_62, -, h_le_hyp_4568⟩ := dual E.K ⊥ ι ξ ((MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 ξ).2 hξ)
  have h_ne_zero_hyp_416 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • complexAnalyticDef_62 j
  have h_step_hyp_60260 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * complexAnalyticDef_62 j (ξ k) = _
    rw [h_le_hyp_4568]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have h_le_hyp_352 : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [h_step_hyp_60260]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, sub_eq_zero]
      simp_rw [h_step_hyp_60260]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (h_ne_zero_hyp_416 k)]
  have h_step_hyp_11562 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => h_mem_hyp_2030 a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => h_step_hyp_11562 (hadj a ha)
  have abelianHeightsDef_168 := hA h (Set.mem_insert _ _)
  have h_abs_hyp_36 : ∀ j, F j u / u ∈ O := fun j =>
    matrix_linear_mem_lem_926 h_step_hyp_37534 O R h_step_hyp_45850 h_step_hyp_18912 (F j) (h_step_hyp_38532 (F j) (h_le_hyp_352 j)).1 N hh (h_mem_hyp_2030 h trivial abelianHeightsDef_168.1 abelianHeightsDef_168.2)
      ((h_step_hyp_38532 (F j) (h_le_hyp_352 j)).2 h trivial abelianHeightsDef_168.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have h_step_hyp_40776 : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (h_step_hyp_63358 j)).1
  have h_step_hyp_36800 : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, ← hsum]
  rw [h_step_hyp_36800, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (h_step_hyp_40776 j) (h_abs_hyp_36 j)

end Arithmetic2.PolynomialRingsNs858
