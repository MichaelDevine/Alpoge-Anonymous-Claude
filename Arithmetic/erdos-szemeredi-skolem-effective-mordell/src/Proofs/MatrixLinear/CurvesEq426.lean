module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois4
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois2
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEqPart3
public import Proofs.ArtinGalois.CurvesPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace MatrixLinearNs1904

open Polynomial IntermediateField
open Arithmetic2.CoreArithmeticNs3454 (IsValIffPred IsPolynomialRingsEqPred4 IsArtinGaloisMemPred28 mvpolyPolyDerivDef_20 artin_galois_eq_lem_5558
  artin_galois_eq_lem_3524)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem val_eq_lem_426 [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : IsArtinGaloisMemPred28 F K O) (h_eq_hyp_2826 : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, IsValIffPred K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs108.ideal_prop_lem_62 hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have val_fld_5022 : ∀ c : C, (c : K) ∈ O := fun c ↦
    (Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs108.core_arithmetic_iff_lem_858 s c).2 c.2 O hO h_eq_hyp_2826
  let φ : C →+* O := (algebraMap C K).codRestrict O val_fld_5022
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, h_eq_hyp_5250⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply h_eq_hyp_5250
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have abelian_heights_eq_lem_1782 : b ∉ p := by rw [hp, Ideal.mem_bot]; exact polynomial_rings_eq_lem_496
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b abelian_heights_eq_lem_1782, div_one]
    exact (O.valuation_le_one_iff _).2 (val_fld_5022 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R
      p.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have h_eq_hyp_7502 : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := deriv_coeff_nat_deg_le_lem_6 a ha0
    obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 b polynomial_rings_eq_lem_496
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 polynomial_rings_eq_lem_496)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have h_val_hyp_50 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 c hc0
  have h_coeff_hyp_50 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at h_val_hyp_50; exact lt_irrefl _ h_val_hyp_50
  have h_le_hyp_8336 : O.valuation π ≠ 0 := by
    intro h
    have h_le_hyp_10988 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow core_arithmetic_le_lem_1142] at hn
    exact h_le_hyp_10988 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne h_coeff_hyp_50 fun h ↦ by
    rw [hn, h, one_pow] at h_val_hyp_50; exact lt_irrefl _ h_val_hyp_50
  exact ⟨π, Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2542.artin_galois_prop_of_val_lem_4 (ψ ϖ).2 hlt
    (fun h ↦ h_le_hyp_8336 (by rw [h, map_zero])) h_eq_hyp_7502, h_eq_hyp_7502⟩

private theorem val_eq_lem_318 {O : ValuationSubring K} {π x : K} (nat_deg_lt_fld_2 : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have abs_sum_le_lem_246 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr abs_sum_le_lem_246) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ abs_sum_le_lem_246) hab

private theorem val_eq_lem_12 [CharZero F] {O : ValuationSubring K} (hO : IsArtinGaloisMemPred28 F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.val_eq_lem_416
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem matrix_linear_eq_lem_12254 [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = mvpolyPolyDerivDef_20 F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_eq_lem_3784 ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem matrix_linear_ne_zero_lem_134 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : IsArtinGaloisMemPred28 F K O) {π : K}
    (hπ : IsValIffPred K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have h_ne_zero_hyp_1270 := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2790.artin_galois_prop_lem_1470 hO hπ
  have := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1610.artin_galois_finite_lem ht hfin h_ne_zero_hyp_1270
  exact (Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_eq_lem_7846 h_ne_zero_hyp_1270).1

private theorem val_exists_of_irred_lem [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : IsPolynomialRingsEqPred4 F K t p O) {π : K}
    (hπ : IsValIffPred K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have polynomial_rings_eq_lem_1442 : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, h_ideal_mem_hyp_32, hw1, h_eq_hyp_6708⟩ :=
    Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.deg_lt_of_det_lem hO hp polynomial_rings_eq_lem_1442 hπ
  refine ⟨m + 1, w, m.succ_pos, h_ideal_mem_hyp_32, hw1, h_eq_hyp_6708, ?_⟩
  have h_step_hyp_24056 := (Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_eq_lem_7846 (K := K) ht).1
  have h_eq_hyp_3704 : D π = mvpolyPolyDerivDef_20 F K t π := by
    rw [matrix_linear_eq_lem_12254 ht D h_step_hyp_24056 π, hD, mul_one]
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.2.1
  have abs_sum_le_lem_246 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2
  have hs0 : mvpolyPolyDerivDef_20 F K t π ≠ 0 := by
    intro h0
    apply matrix_linear_ne_zero_lem_134 ht hfin hO.1 hπ
    rw [Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_eq_lem_3784 ht h_step_hyp_24056 π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := artin_galois_eq_lem_3524 artin_galois_eq_lem_5558 F K t p O π ht hfin hp hO hπ
  have h_step_hyp_61424 : mvpolyPolyDerivDef_20 F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 polynomial_rings_eq_lem_1442) nat_deg_lt_fld_2
  have hX := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.val_eq_lem_416 h_step_hyp_61424 h1 (by rwa [inv_div])
  rw [← h_eq_hyp_3704, h_eq_hyp_6708, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq abs_sum_le_lem_246] at hX
  exact hX

private theorem val_le_lem_82 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : IsArtinGaloisMemPred28 F K O) {π : K} (hπ : IsValIffPred K O π) {e : ℕ}
    (h_eq_hyp_322 : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [matrix_linear_eq_lem_12254 ht D (matrix_linear_ne_zero_lem_134 ht hfin hO hπ) u, map_mul, mul_assoc, h_eq_hyp_322]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (artin_galois_eq_lem_5558 F K t ht hfin O π hO hπ u hu))

private theorem matrix_linear_mem_lem_434 (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem matrix_linear_mem_lem_934 (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem deriv_mem_lem_44 (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
    (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) -
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y ∈
        Algebra.adjoin F ({t, y} : Set K) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, derivative_add, eval₂_add, map_add]
    convert Subalgebra.add_mem _ hp hq using 1
    ring
  | monomial n c =>
    have h1 : D (aeval t c) = aeval t (derivative c) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hmem : y ^ n * aeval t (derivative c) ∈ Algebra.adjoin F ({t, y} : Set K) :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t))
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul]
    convert hmem using 1
    ring

private theorem matrix_linear_ne_zero_lem_740 {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (h_step_hyp_46168 : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have h_step_hyp_7018 : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_7018.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, h_step_hyp_46168]
      trivial
    exact h
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff F (c : K)).mp c.2
    rw [IntermediateField.algebraMap_apply, hab]
    by_cases hb : aeval t b = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hb, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨b, fun h => hb (by rw [h, map_zero]), ?_⟩
      rw [mul_div_cancel₀ _ hb]
      exact hadj a
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ + x₂) =
        aeval t b₂ * (aeval t b₁ * x₁) + aeval t b₁ * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hadj b₂) m₁)
      (Subalgebra.mul_mem _ (hadj b₁) m₂)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ * x₂) = (aeval t b₁ * x₁) * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ m₁ m₂

private theorem finrank_le_of_irred_val_lem {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : IsPolynomialRingsEqPred4 F K t p O)
    (polynomial_rings_eq_lem_1442 : aeval t p ≠ 0) {π : K} (hπ : IsValIffPred K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (h_eq_hyp_6708 : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨val_fld_6744, nat_deg_lt_fld_2, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π val_fld_6744).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have prop_fld_54 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [h_eq_hyp_6708, map_mul, hw1, mul_one, map_pow]
  have coeff_ne_zero_of_val_lem : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij h_le_hyp_13486 heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h_det_mem_hyp : (d : K) ≠ 0 := by exact_mod_cast hd
    have h_ne_zero_hyp_1252 : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i prop_fld_54) heq, mul_comm]
    have zmodDef_48 : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr h_det_mem_hyp) hcd
    rcases Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.val_le_of_irred_lem_2 hO hp polynomial_rings_eq_lem_1442 (SetLike.coe_mem _) h_ne_zero_hyp_1252
      with h1 | h1
    · rw [zmodDef_48] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [zmodDef_48, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr prop_fld_54) hlt (by omega)))
  have hli : LinearIndependent F⟮t⟯ fun n : Fin e => π ^ (n : ℕ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hsum' : ∑ n ∈ s, (g n : K) * π ^ (n : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hsum
    rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0)
      (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
    obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
      (fun n => O.valuation ((g n : K) * π ^ (n : ℕ))) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have h_ne_zero_hyp_298 : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact coeff_ne_zero_of_val_lem _ _ _ _ hgn h_ne_zero_hyp_298 hl j.2
      · exact (coeff_ne_zero_of_val_lem _ _ _ _ h_ne_zero_hyp_298 hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast h_ne_zero_hyp_298) (pow_ne_zero _ nat_deg_lt_fld_2) heq
  simpa using hli.fintype_card_le_finrank

private theorem irred_val_lt_lem {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : IsArtinGaloisMemPred28 F K O) (h_mem_hyp_2992 : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (WittSubspaceNs276.artin_galois_mem_of_irred_val_lem hfin hO h_mem_hyp_2992 (fun p hp => not_lt.mpr (h p hp)) x)

private theorem artin_galois_mem_of_val_lem_34 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (h_step_hyp_1450 : IsModel P t y) (h_step_hyp_18768 : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : IsArtinGaloisMemPred28 F K O) (h_mem_hyp_2992 : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := h_step_hyp_1450.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h_step_hyp_1450.natDegree_eq ▸ h_step_hyp_1450.natDegree_pos)
  by_cases core_arithmetic_eq_lem_7230 : ∀ x : K, x ∈ O
  · exact core_arithmetic_eq_lem_7230 _
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨x₀, hx₀⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨p, hp, h_lt_hyp_2224⟩ := irred_val_lt_lem hfin hO h_mem_hyp_2992 hx₀
  have h_step_hyp_11210 : IsPolynomialRingsEqPred4 F K t p O := ⟨hO, h_mem_hyp_2992, h_lt_hyp_2224⟩
  obtain ⟨π, hπ, h_eq_hyp_7502⟩ := val_eq_lem_426 ht hO h_mem_hyp_2992 ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, h_ideal_mem_hyp_32, hw1, h_eq_hyp_6708, h_eq_hyp_322⟩ := val_exists_of_irred_lem ht hfin D hD hp h_step_hyp_11210 hπ
  have h_eq_hyp_1464 := matrix_linear_ne_zero_lem_134 ht hfin hO hπ
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.2.1
  have h_step_hyp_58714 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have abs_sum_le_lem_246 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at h_eq_hyp_322
    have h_eq_hyp_3704 : O.valuation (D π) = 1 := mul_right_cancel₀ abs_sum_le_lem_246 (h_eq_hyp_322.trans (one_mul _).symm)
    rw [matrix_linear_eq_lem_12254 ht D h_eq_hyp_1464 f]
    exact mul_mem (artin_galois_eq_lem_5558 F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp h_eq_hyp_3704.le)
  obtain ⟨c, hc⟩ := hdisc
  have h_mem_hyp_2236 : aeval t c ∈ O := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_mem_of_mvpoly_poly_lem_90 hO h_mem_hyp_2992 c
  have h_mem_hyp_48 : aeval t P.discr ∈ O := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_mem_of_mvpoly_poly_lem_90 hO h_mem_hyp_2992 _
  have h_abs_le_hyp_96 : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_mem_hyp_48) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_mem_hyp_2236)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have h_mem_hyp_2612 : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_mem_of_mvpoly_poly_lem_90 hO h_mem_hyp_2992 g)
    have hint : IsIntegral O y := ⟨P.map ψ, h_step_hyp_18768.map ψ, by rw [eval₂_map]; exact h_step_hyp_1450.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have h_step_hyp_46168 : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨h_mem_hyp_2992, Set.singleton_subset_iff.mpr h_mem_hyp_2612⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := h_step_hyp_1450.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), h_step_hyp_18768.leadingCoeff, mul_one] at hab
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, h_step_hyp_1450.root, zero_mul, zero_add, eval₂_C] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hbO : b.eval₂ φ y ∈ O := h_step_hyp_46168 (matrix_linear_mem_lem_934 t y b)
  have h_mem_hyp_922 : u ∈ O := h_step_hyp_46168 (matrix_linear_mem_lem_934 t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation matrix_linear_eq_of_mvpoly_poly_lem_12
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, h_abs_le_hyp_96] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_mem_hyp_922) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have h_eq_hyp_8564 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨h_mem_hyp_2992,
      Set.insert_subset_iff.mpr ⟨h_mem_hyp_2612, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have h_mem_hyp_1842 : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have h_mem_hyp_268 : D t ∈ B := by rw [hD]; exact B.one_mem
  have h_mem_hyp_3150 : D y ∈ B := by
    have h := deriv_mem_lem_44 D hD y P
    rw [h_step_hyp_1450.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem h_mem_hyp_1842) (hsub h)
  have h_mem_hyp_2752 : D u ∈ B := matrix_linear_mem_lem_434 D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact h_mem_hyp_268
      · rw [Set.mem_singleton_iff.mp hs]; exact h_mem_hyp_3150)
    (matrix_linear_mem_lem_934 t y (derivative P))
  have h_step_hyp_40508 : ∀ z ∈ B, D z ∈ B := fun z hz => matrix_linear_mem_lem_434 D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact h_mem_hyp_268
      · exact h_mem_hyp_3150
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem h_mem_hyp_1842 2)) h_mem_hyp_2752) hz
  have h_step_hyp_30152 : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h h_eq_hyp_6446 h_step_hyp_46954
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; rw [map_zero] at h_step_hyp_46954; exact pow_ne_zero N abs_sum_le_lem_246 h_step_hyp_46954.symm
    set g := h / π ^ N with hg
    have h_eq_hyp_9086 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N nat_deg_lt_fld_2)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, h_step_hyp_46954, map_pow, div_self (pow_ne_zero _ abs_sum_le_lem_246)]
    have h_mem_hyp_4208 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := artin_galois_eq_lem_5558 F K t ht hfin O π hO hπ g h_mem_hyp_4208
    have h_eq_hyp_6942 : D h = π ^ (N - 1) * D π * ((N : K) * g + π * mvpolyPolyDerivDef_20 F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [h_eq_hyp_9086, Derivation.leibniz, Derivation.leibniz_pow, matrix_linear_eq_lem_12254 ht D h_eq_hyp_1464 g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := val_eq_lem_12 hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * mvpolyPolyDerivDef_20 F K π g) = 1 := by
      have hlt : O.valuation (π * mvpolyPolyDerivDef_20 F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) h_step_hyp_58714
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have h_ideal_eq_hyp_44 : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [h_eq_hyp_6942, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, h_eq_hyp_322, ← pow_succ,
        Nat.sub_add_cancel hN]
    have h_ne_zero_hyp_696 : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h_ideal_eq_hyp_44; exact pow_ne_zero N abs_sum_le_lem_246 h_ideal_eq_hyp_44.symm
    obtain ⟨a', b', hab'⟩ := h_eq_hyp_7502 (D h) h_ne_zero_hyp_696
    have hM := val_eq_lem_318 nat_deg_lt_fld_2 h_step_hyp_58714 (h_eq_hyp_8564 _ (h_step_hyp_40508 h h_eq_hyp_6446)) hab'
    rw [hM, ← pow_add] at h_ideal_eq_hyp_44
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr abs_sum_le_lem_246) h_step_hyp_58714.ne h_ideal_eq_hyp_44
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (h_step_hyp_40508 h h_eq_hyp_6446) hM) dvd_rfl
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_ne_zero_hyp_1932, h_step_hyp_59864⟩ := matrix_linear_ne_zero_lem_740 hfin h_step_hyp_1450.adjoin_eq π
  obtain ⟨j, hj⟩ := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.val_eq_of_irred_lem h_step_hyp_11210 hp h_ne_zero_hyp_1932
  have core_arithmetic_eq_lem_15176 : O.valuation (aeval t matrix_det_ne_zero_of_lin_indep_lem_4 * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, h_eq_hyp_6708, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := h_step_hyp_30152 _ _ (hsub h_step_hyp_59864) core_arithmetic_eq_lem_15176
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem IsAbsExistsPred328 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (h_step_hyp_1450 : IsModel P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : IsArtinGaloisMemPred28 F K O) (h_mem_hyp_2992 : t ∈ O) (h_step_hyp_37146 : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := h_step_hyp_1450.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h_step_hyp_1450.natDegree_eq ▸ h_step_hyp_1450.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have h_step_hyp_56624 : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.val_eq_lem_416 hr0
      (Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_mem_of_mvpoly_poly_lem_90 hO h_mem_hyp_2992 r) h] at h_step_hyp_37146
    exact lt_irrefl _ h_step_hyp_37146
  obtain ⟨p, hp, h_lt_hyp_2224⟩ := irred_val_lt_lem hfin hO h_mem_hyp_2992 h_step_hyp_56624
  have h_step_hyp_11210 : IsPolynomialRingsEqPred4 F K t p O := ⟨hO, h_mem_hyp_2992, h_lt_hyp_2224⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.polynomial_rings_prop_of_mvpoly_poly_lem_286 h_step_hyp_11210
      ((hp.coprime_iff_not_dvd).mpr h)] at h_step_hyp_37146
    exact lt_irrefl _ h_step_hyp_37146
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.polynomial_rings_prop_of_mvpoly_poly_lem_286 h_step_hyp_11210 ((hp.coprime_iff_not_dvd).mpr hps)
  have h_eq_hyp_2826 : aeval t s ∈ O := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs2198.artin_galois_mem_of_mvpoly_poly_lem_90 hO h_mem_hyp_2992 s
  obtain ⟨π, hπ, h_eq_hyp_7502⟩ := val_eq_lem_426 ht hO h_mem_hyp_2992 ⟨_, h_step_hyp_56624⟩
  obtain ⟨e, w, he, h_ideal_mem_hyp_32, hw1, h_eq_hyp_6708, h_eq_hyp_322⟩ := val_exists_of_irred_lem ht hfin D hD hp h_step_hyp_11210 hπ
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.2.1
  have h_step_hyp_58714 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have abs_sum_le_lem_246 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2
  set W := w * aeval t s with hW
  have h_eq_hyp_702 : aeval t (p * s) = π ^ e * W := by rw [map_mul, h_eq_hyp_6708, hW]; ring
  have val_fld_3716 : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have h_det_mem_hyp_6 : W ∈ O := mul_mem h_ideal_mem_hyp_32 h_eq_hyp_2826
  refine ⟨e, π, he, ?_, nat_deg_lt_fld_2, h_step_hyp_58714, ?_, ?_, ?_⟩
  · rw [h_step_hyp_1450.natDegree_eq]
    exact finrank_le_of_irred_val_lem hfin hp h_step_hyp_11210 (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 h_eq_hyp_6708
  · intro f hf
    obtain ⟨a, b, hab⟩ := h_eq_hyp_7502 f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ abs_sum_le_lem_246, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ abs_sum_le_lem_246)]
    exact hab
  · rw [h_eq_hyp_702, map_mul, val_fld_3716, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m nat_deg_lt_fld_2
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ abs_sum_le_lem_246)]
    have h_mem_hyp_4208 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have h_step_hyp_40508 : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ nat_deg_lt_fld_2, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with abs_eq_lem_1044
    have h_step_hyp_30922 : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', h_eq_hyp_702, hfg, Derivation.leibniz, h_step_hyp_40508, Derivation.leibniz, Derivation.leibniz_pow,
        abs_eq_lem_1044]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have h_mem_hyp_3834 : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [abs_eq_lem_1044, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have h_lt_hyp_516 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have h_step_hyp_3412 := val_le_lem_82 ht hfin D hO hπ h_eq_hyp_322 h_mem_hyp_4208
      have h_le_hyp_9018 := val_le_lem_82 ht hfin D hO hπ h_eq_hyp_322 h_det_mem_hyp_6
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, val_fld_3716, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt h_step_hyp_3412 h_step_hyp_58714
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr h_mem_hyp_3834)).trans
          h_le_hyp_9018) h_step_hyp_58714
    rw [h_step_hyp_30922, map_mul, map_zpow₀, ← hvf]
    have core_arithmetic_eq_zero_lem_46 : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr core_arithmetic_eq_zero_lem_46) h_lt_hyp_516

end MatrixLinearNs1904

open MatrixLinearNs1904 in
public theorem matrix_linear_eq_lem_1760 : IsArtinGaloisEqPred1038 := by
  intro _ F K _ _ _ _ P t y r D k O _ h_step_hyp_1450 h_step_hyp_18768 hD hr hdisc hO h_mem_hyp_2992
  exact ⟨fun h1 f hf => artin_galois_mem_of_val_lem_34 D h_step_hyp_1450 h_step_hyp_18768 hD hdisc hO h_mem_hyp_2992 h1 hf,
    fun hlt => IsAbsExistsPred328 D h_step_hyp_1450 hD hr hO h_mem_hyp_2992 hlt⟩

end Corollaries.Curves
