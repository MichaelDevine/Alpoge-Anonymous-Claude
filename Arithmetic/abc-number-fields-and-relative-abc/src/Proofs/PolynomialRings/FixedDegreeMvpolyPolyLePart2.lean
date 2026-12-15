import Proofs.PolynomialRings.FixedDegreeMvpolyPolySuppPart3
import Proofs.PolynomialRings.FixedDegreePolynomialRingsEqPart8
import Proofs.PolynomialRings.FixedDegreePolynomialRings256Part2
import Proofs.WittSubspace.FixedDegreeLogHeightLePart6

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open AbcStatement (ht)
open Fintype (card)

private theorem mvpoly_poly_le_lem_70 (witt_subspace_eq_of_mvpoly_poly_lem_350 : EffectiveForm.CombinatoricsGraphNs518) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → Bounded2 g P → Bounded2 g' P) ∧
      (∀ g, Bounded2 g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, Bounded2 g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), Bounded2 g P → Bounded2 g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g' Q → Bounded2 (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded2 g (f i)) →
        Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (witt_subspace_eq_of_mvpoly_poly_lem_350 σ τ g g' P P).1 h hP, fun g => (witt_subspace_eq_of_mvpoly_poly_lem_350 σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (witt_subspace_eq_of_mvpoly_poly_lem_350 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (witt_subspace_eq_of_mvpoly_poly_lem_350 σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((witt_subspace_eq_of_mvpoly_poly_lem_350 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (witt_subspace_eq_of_mvpoly_poly_lem_350 σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem mvpoly_poly_coeff_le_lem_94 (witt_subspace_eq_of_mvpoly_poly_lem_350 : EffectiveForm.CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : Bounded2 g q) : EffectiveForm.PolynomialRingsNs1488 g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (mvpoly_poly_le_lem_70 (τ := σ) witt_subspace_eq_of_mvpoly_poly_lem_350).2.1 g

private theorem mvpoly_poly_prop_lem_186 (witt_subspace_eq_of_mvpoly_poly_lem_350 : EffectiveForm.CombinatoricsGraphNs518) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    EffectiveForm.PolynomialRingsNs1488 g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (mvpoly_poly_le_lem_70 (τ := σ) witt_subspace_eq_of_mvpoly_poly_lem_350).2.2.1 g
  · exact (mvpoly_poly_le_lem_70 (τ := σ) witt_subspace_eq_of_mvpoly_poly_lem_350).2.1 g

private theorem polynomial_rings_le_lem_706 {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem polynomial_rings_lt_lem_212 : IsWittSubspaceEqPred814 := by
  intro IsLogPrimeEqPred coreArithmeticDef_1626 denominator witt_subspace_eq_of_mvpoly_poly_lem_350 merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g lin_indep_exists_lem hn hy
    hyg hγ hsize hchain F _ _ J c t a b matrix_eq_zero_lem_168 hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have matrix_linear_eq_lem_5150 : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have h_le_hyp_3188 : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have h_le_hyp_7912 : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have h_le_hyp_2622 : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := mvpoly_poly_le_lem_70 (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨h_step_hyp_31714, -, -, -, -, -⟩ := mvpoly_poly_le_lem_70 (σ := γ ⊕ ι) (τ := μ) witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨mono₁, -, -, h_step_hyp_31560, -, -⟩ := mvpoly_poly_le_lem_70 (σ := Option γ ⊕ WittSubspaceNs64 ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) witt_subspace_eq_of_mvpoly_poly_lem_350
  have h_step_hyp_20072 : polynomialRingsDef_256 n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ polynomialRingsDef_256 n g := by rw [h_step_hyp_20072]; nlinarith
  have h_step_hyp_2866 : g ≤ polynomialRingsDef_256 n g := by rw [h_step_hyp_20072]; nlinarith
  have h_exists_hyp_126 : artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) + 4 * g = polynomialRingsDef_104 n g := rfl
  have hcover : ∀ j, EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1084 (polynomialRingsDef_256 n g) (𝒜.SchemesCurvesNs32 j) := fun j =>
    ⟨h_step_hyp_31714 h_step_hyp_2866 hsize.1, mvpoly_poly_prop_lem_186 witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega), fun f i => mvpoly_poly_coeff_le_lem_94 witt_subspace_eq_of_mvpoly_poly_lem_350 (h_step_hyp_31714 h_step_hyp_2866 (hsize.2.1 j f i)),
      fun f => mvpoly_poly_coeff_le_lem_94 witt_subspace_eq_of_mvpoly_poly_lem_350 (h_step_hyp_31714 h_step_hyp_2866 (hsize.2.2.1 j f))⟩
  choose den cof num hden h_eq_hyp_4600 hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.SchemesCurvesNs32 j) (n * g) 0 (polynomialRingsDef_256 n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', h_step_hyp_41822, h_le_hyp_10960⟩ := mvpoly_poly_eq_lem_158 (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (polynomialRingsDef_104 n g)
    fun i => h_step_hyp_31714 (by omega) (hsize.2.2.2 i)
  have hL := polynomial_rings_le_lem_396 coreArithmeticDef_1626 hn hny hyg
  have hsL : IsPolynomialRingsLePred172 n y g = (polynomialRingsDef_104 n g + 2) ^ 20 + 4 * artinGaloisDef_40 0 1 (polynomialRingsDef_1246 n g) + 4 + polynomialRingsDef_140 y +
      g * artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) + 2 * polynomialRingsDef_104 n g + g * g + 2 * g + 2 := rfl
  have h_le_hyp_10730 : polynomialRingsDef_104 n g ≤ (polynomialRingsDef_104 n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_step_hyp_44590 : card μ * artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) ≤ g * artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) := Nat.mul_le_mul_right _ hμg
  have h_le_hyp_5914 : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine witt_subspace_prop_of_mvpoly_poly_lem_212 IsLogPrimeEqPred denominator witt_subspace_eq_of_mvpoly_poly_lem_350 (ArtinGaloisNs1534 := fun g => (g + 2) ^ 20) (MatrixLinearNs1836 := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (polynomialRingsDef_104 n g) (polynomialRingsDef_1246 n g) (IsPolynomialRingsLePred172 n y g) (polynomialRingsDef_140 y)
    ((polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (polynomialRingsDef_1136 g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    lin_indep_exists_lem den cof num ρ' hn hchain hpres h_le_hyp_10960 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (h_eq_hyp_4600 j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, polynomialRingsDef_140]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (h_step_hyp_41822 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [polynomialRingsDef_1246]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => polynomial_rings_le_lem_1766 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b matrix_eq_zero_lem_168 hct hD hβ hρ hza hzb
  · have h : g ≤ polynomialRingsDef_104 n g := by omega
    exact ⟨h_step_hyp_31714 h hsize.1, fun j f i => h_step_hyp_31714 h (hsize.2.1 j f i), fun j f => h_step_hyp_31714 h (hsize.2.2.1 j f),
      fun i => h_step_hyp_31714 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      polynomialRingsDef_140]
    exact polynomial_rings_le_lem_706 hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => h_step_hyp_31560 (mvpolyPolyDerivDef_2 j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have h_card_le_hyp_132 : (Finset.univ.erase l.1).card * artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) ≤ g * artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (h_step_hyp_31560 _ (hnum l.1 l.2)) (prod _ _ fun j _ => h_step_hyp_31560 (mvpolyPolyDerivDef_2 j) (hden j)))
    rw [hsL]
    omega
  · rw [polynomialRingsDef_1246]
    omega

end Arithmetic2.FixedDegree
