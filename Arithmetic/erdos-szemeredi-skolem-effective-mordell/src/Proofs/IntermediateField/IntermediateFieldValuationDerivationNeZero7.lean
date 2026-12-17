module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule11
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation49
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq34
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace IntermediateFieldValuationNs48

open Polynomial IntermediateField
open aux_sym_5167.aux_sym_9420 (auxDef_7 aux_decl_277 algHomDef_96 auxDef_3016 aux_lem_17812
  aux_lem_11471)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem aux_ne_zero_lem_1087 [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : algHomDef_96 F K O) (h_step_16278 : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, auxDef_7 K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := aux_sym_5167.aux_sym_9420.aux_sym_431.aux_lem_19072 hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have aux_sym_8237 : ∀ c : C, (c : K) ∈ O := fun c ↦
    (aux_sym_5167.aux_sym_9420.aux_sym_431.aux_sym_9064 s c).2 c.2 O hO h_step_16278
  let φ : C →+* O := (algebraMap C K).codRestrict O aux_sym_8237
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, h_step_30374⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply h_step_30374
    have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have aux_sym_6233 : b ∉ p := by rw [hp, Ideal.mem_bot]; exact aux_sym_989
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b aux_sym_6233, div_one]
    exact (O.valuation_le_one_iff _).2 (aux_sym_8237 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have aux_sym_5406 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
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
  have h_step_43002 : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := aux_sym_5406 a ha0
    obtain ⟨n, hn⟩ := aux_sym_5406 b aux_sym_989
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 aux_sym_989)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have h_step_8484 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := aux_sym_5406 c hc0
  have h_step_33313 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have aux_sym_1930 : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at h_step_8484; exact lt_irrefl _ h_step_8484
  have h_step_29846 : O.valuation π ≠ 0 := by
    intro h
    have h_step_39290 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow aux_sym_1930] at hn
    exact h_step_39290 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne h_step_33313 fun h ↦ by
    rw [hn, h, one_pow] at h_step_8484; exact lt_irrefl _ h_step_8484
  exact ⟨π, aux_sym_5167.aux_sym_9420.AuxNs5580.aux_lem_2241 (ψ ϖ).2 hlt
    (fun h ↦ h_step_29846 (by rw [h, map_zero])) h_step_43002, h_step_43002⟩

private theorem aux_eq_lem_11071 {O : ValuationSubring K} {π x : K} (aux_sym_5293 : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have aux_sym_10642 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_5293
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr aux_sym_10642) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ aux_sym_10642) hab

private theorem aux_eq_lem_235 [CharZero F] {O : ValuationSubring K} (hO : algHomDef_96 F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_eq_lem_15137
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem eq_of_derivation_kaehler_lem_2 [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = auxDef_3016 F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    aux_sym_5167.aux_sym_9420.aux_sym_7555.kaehler_eq_lem_7 ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem kaehler_ne_zero_lem [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : algHomDef_96 F K O) {π : K}
    (hπ : auxDef_7 K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have h_step_35391 := aux_sym_5167.aux_sym_9420.AuxNs6054.aux_lem_15054 hO hπ
  have := aux_sym_5167.aux_sym_9420.AuxNs3611.aux_lem_497 ht hfin h_step_35391
  exact (aux_sym_5167.aux_sym_9420.aux_sym_7555.kaehler_ne_zero_lem_3 h_step_35391).1

private theorem aeval_lt_of_derivation_poly_lem [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : aux_decl_277 F K t p O) {π : K}
    (hπ : auxDef_7 K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have aux_sym_2439 : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, h_step_18087, hw1, h_step_38512⟩ :=
    aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_lem_29245 hO hp aux_sym_2439 hπ
  refine ⟨m + 1, w, m.succ_pos, h_step_18087, hw1, h_step_38512, ?_⟩
  have h_step_21322 := (aux_sym_5167.aux_sym_9420.aux_sym_7555.kaehler_ne_zero_lem_3 (K := K) ht).1
  have h_step_21017 : D π = auxDef_3016 F K t π := by
    rw [eq_of_derivation_kaehler_lem_2 ht D h_step_21322 π, hD, mul_one]
  have aux_sym_5293 : π ≠ 0 := hπ.2.1
  have aux_sym_10642 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_5293
  have hs0 : auxDef_3016 F K t π ≠ 0 := by
    intro h0
    apply kaehler_ne_zero_lem ht hfin hO.1 hπ
    rw [aux_sym_5167.aux_sym_9420.aux_sym_7555.kaehler_eq_lem_7 ht h_step_21322 π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := aux_lem_11471 aux_lem_17812 F K t p O π ht hfin hp hO hπ
  have h_step_54353 : auxDef_3016 F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 aux_sym_2439) aux_sym_5293
  have hX := aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_eq_lem_15137 h_step_54353 h1 (by rwa [inv_div])
  rw [← h_step_21017, h_step_38512, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq aux_sym_10642] at hX
  exact hX

private theorem le_of_derivation_lem_37 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : algHomDef_96 F K O) {π : K} (hπ : auxDef_7 K O π) {e : ℕ}
    (h_step_2030 : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [eq_of_derivation_kaehler_lem_2 ht D (kaehler_ne_zero_lem ht hfin hO hπ) u, map_mul, mul_assoc, h_step_2030]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (aux_lem_17812 F K t ht hfin O π hO hπ u hu))

private theorem mem_of_derivation_subalgebra_lem_2 (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem poly_alg_hom_mem_lem (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem poly_alg_hom_mem_of_derivation_lem (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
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

private theorem poly_aeval_ne_zero_lem_18 {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (h_step_40749 : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have h_step_6147 : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_step_6147.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, h_step_40749]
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

private theorem finrank_le_of_poly_aeval_lem {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : aux_decl_277 F K t p O)
    (aux_sym_2439 : aeval t p ≠ 0) {π : K} (hπ : auxDef_7 K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (h_step_38512 : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨aux_sym_10996, aux_sym_5293, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π aux_sym_10996).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have aux_sym_681 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_5293
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [h_step_38512, map_mul, hw1, mul_one, map_pow]
  have aux_sym_8036 : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij h_step_48618 heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h_step_2288 : (d : K) ≠ 0 := by exact_mod_cast hd
    have h_step_35015 : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i aux_sym_681) heq, mul_comm]
    have aux_sym_1515 : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr h_step_2288) hcd
    rcases aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_sym_4522 hO hp aux_sym_2439 (SetLike.coe_mem _) h_step_35015
      with h1 | h1
    · rw [aux_sym_1515] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [aux_sym_1515, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr aux_sym_681) hlt (by omega)))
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
    have h_step_9107 : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact aux_sym_8036 _ _ _ _ hgn h_step_9107 hl j.2
      · exact (aux_sym_8036 _ _ _ _ h_step_9107 hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast h_step_9107) (pow_ne_zero _ aux_sym_5293) heq
  simpa using hli.fintype_card_le_finrank

private theorem poly_aeval_lt_lem {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : algHomDef_96 F K O) (h_step_38711 : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (AuxNs1765.mem_of_poly_aeval_lem_2 hfin hO h_step_38711 (fun p hp => not_lt.mpr (h p hp)) x)

private theorem aux_mem_lem_1759 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (h_step_1237 : AuxNs6188 P t y) (h_step_16576 : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : algHomDef_96 F K O) (h_step_38711 : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := h_step_1237.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h_step_1237.natDegree_eq ▸ h_step_1237.natDegree_pos)
  by_cases aux_sym_3246 : ∀ x : K, x ∈ O
  · exact aux_sym_3246 _
  push Not at aux_sym_3246
  obtain ⟨x₀, hx₀⟩ := aux_sym_3246
  obtain ⟨p, hp, h_step_54241⟩ := poly_aeval_lt_lem hfin hO h_step_38711 hx₀
  have h_step_9840 : aux_decl_277 F K t p O := ⟨hO, h_step_38711, h_step_54241⟩
  obtain ⟨π, hπ, h_step_43002⟩ := aux_ne_zero_lem_1087 ht hO h_step_38711 ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, h_step_18087, hw1, h_step_38512, h_step_2030⟩ := aeval_lt_of_derivation_poly_lem ht hfin D hD hp h_step_9840 hπ
  have h_step_8497 := kaehler_ne_zero_lem ht hfin hO hπ
  have aux_sym_5293 : π ≠ 0 := hπ.2.1
  have h_step_51978 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have aux_sym_10642 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_5293
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at h_step_2030
    have h_step_21017 : O.valuation (D π) = 1 := mul_right_cancel₀ aux_sym_10642 (h_step_2030.trans (one_mul _).symm)
    rw [eq_of_derivation_kaehler_lem_2 ht D h_step_8497 f]
    exact mul_mem (aux_lem_17812 F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp h_step_21017.le)
  obtain ⟨c, hc⟩ := hdisc
  have h_step_29086 : aeval t c ∈ O := aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_sym_8037 hO h_step_38711 c
  have h_step_452 : aeval t P.discr ∈ O := aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_sym_8037 hO h_step_38711 _
  have h_step_16249 : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_step_452) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_step_29086)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have h_step_33697 : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_sym_8037 hO h_step_38711 g)
    have hint : IsIntegral O y := ⟨P.map ψ, h_step_16576.map ψ, by rw [eval₂_map]; exact h_step_1237.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have h_step_40749 : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨h_step_38711, Set.singleton_subset_iff.mpr h_step_33697⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := h_step_1237.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), h_step_16576.leadingCoeff, mul_one] at hab
  have aux_sym_398 := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, h_step_1237.root, zero_mul, zero_add, eval₂_C] at aux_sym_398
  have hbO : b.eval₂ φ y ∈ O := h_step_40749 (poly_alg_hom_mem_lem t y b)
  have h_step_11422 : u ∈ O := h_step_40749 (poly_alg_hom_mem_lem t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation aux_sym_398
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, h_step_16249] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_step_11422) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have h_step_48952 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨h_step_38711,
      Set.insert_subset_iff.mpr ⟨h_step_33697, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have h_step_23265 : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have h_step_2878 : D t ∈ B := by rw [hD]; exact B.one_mem
  have h_step_40746 : D y ∈ B := by
    have h := poly_alg_hom_mem_of_derivation_lem D hD y P
    rw [h_step_1237.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem h_step_23265) (hsub h)
  have h_step_35723 : D u ∈ B := mem_of_derivation_subalgebra_lem_2 D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact h_step_2878
      · rw [Set.mem_singleton_iff.mp hs]; exact h_step_40746)
    (poly_alg_hom_mem_lem t y (derivative P))
  have h_step_35767 : ∀ z ∈ B, D z ∈ B := fun z hz => mem_of_derivation_subalgebra_lem_2 D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact h_step_2878
      · exact h_step_40746
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem h_step_23265 2)) h_step_35723) hz
  have h_step_26621 : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h h_step_37174 h_step_41484
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have aux_sym_8602 : h ≠ 0 := by rintro rfl; rw [map_zero] at h_step_41484; exact pow_ne_zero N aux_sym_10642 h_step_41484.symm
    set g := h / π ^ N with hg
    have h_step_51965 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N aux_sym_5293)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, h_step_41484, map_pow, div_self (pow_ne_zero _ aux_sym_10642)]
    have h_step_54261 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := aux_lem_17812 F K t ht hfin O π hO hπ g h_step_54261
    have h_step_39816 : D h = π ^ (N - 1) * D π * ((N : K) * g + π * auxDef_3016 F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [h_step_51965, Derivation.leibniz, Derivation.leibniz_pow, eq_of_derivation_kaehler_lem_2 ht D h_step_8497 g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := aux_eq_lem_235 hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * auxDef_3016 F K π g) = 1 := by
      have hlt : O.valuation (π * auxDef_3016 F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) h_step_51978
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have h_step_50115 : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [h_step_39816, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, h_step_2030, ← pow_succ,
        Nat.sub_add_cancel hN]
    have h_step_20341 : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h_step_50115; exact pow_ne_zero N aux_sym_10642 h_step_50115.symm
    obtain ⟨a', b', hab'⟩ := h_step_43002 (D h) h_step_20341
    have hM := aux_eq_lem_11071 aux_sym_5293 h_step_51978 (h_step_48952 _ (h_step_35767 h h_step_37174)) hab'
    rw [hM, ← pow_add] at h_step_50115
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr aux_sym_10642) h_step_51978.ne h_step_50115
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (h_step_35767 h h_step_37174) hM) dvd_rfl
  obtain ⟨aux_sym_1749, h_step_51704, h_step_52965⟩ := poly_aeval_ne_zero_lem_18 hfin h_step_1237.adjoin_eq π
  obtain ⟨j, hj⟩ := aux_sym_5167.aux_sym_9420.aux_sym_7555.aeval_eq_of_poly_lem_16 h_step_9840 hp h_step_51704
  have aux_sym_6589 : O.valuation (aeval t aux_sym_1749 * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, h_step_38512, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := h_step_26621 _ _ (hsub h_step_52965) aux_sym_6589
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem aux_sym_9253 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (h_step_1237 : AuxNs6188 P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : algHomDef_96 F K O) (h_step_38711 : t ∈ O) (h_step_32803 : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := h_step_1237.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h_step_1237.natDegree_eq ▸ h_step_1237.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have h_step_50125 : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_eq_lem_15137 hr0
      (aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_sym_8037 hO h_step_38711 r) h] at h_step_32803
    exact lt_irrefl _ h_step_32803
  obtain ⟨p, hp, h_step_54241⟩ := poly_aeval_lt_lem hfin hO h_step_38711 h_step_50125
  have h_step_9840 : aux_decl_277 F K t p O := ⟨hO, h_step_38711, h_step_54241⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [aux_sym_5167.aux_sym_9420.aux_sym_7555.aeval_eq_lem_40 h_step_9840
      ((hp.coprime_iff_not_dvd).mpr h)] at h_step_32803
    exact lt_irrefl _ h_step_32803
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    aux_sym_5167.aux_sym_9420.aux_sym_7555.aeval_eq_lem_40 h_step_9840 ((hp.coprime_iff_not_dvd).mpr hps)
  have h_step_16278 : aeval t s ∈ O := aux_sym_5167.aux_sym_9420.aux_sym_7555.aux_sym_8037 hO h_step_38711 s
  obtain ⟨π, hπ, h_step_43002⟩ := aux_ne_zero_lem_1087 ht hO h_step_38711 ⟨_, h_step_50125⟩
  obtain ⟨e, w, he, h_step_18087, hw1, h_step_38512, h_step_2030⟩ := aeval_lt_of_derivation_poly_lem ht hfin D hD hp h_step_9840 hπ
  have aux_sym_5293 : π ≠ 0 := hπ.2.1
  have h_step_51978 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have aux_sym_10642 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_5293
  set W := w * aeval t s with hW
  have h_step_4301 : aeval t (p * s) = π ^ e * W := by rw [map_mul, h_step_38512, hW]; ring
  have aux_sym_6200 : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have h_step_11963 : W ∈ O := mul_mem h_step_18087 h_step_16278
  refine ⟨e, π, he, ?_, aux_sym_5293, h_step_51978, ?_, ?_, ?_⟩
  · rw [h_step_1237.natDegree_eq]
    exact finrank_le_of_poly_aeval_lem hfin hp h_step_9840 (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 h_step_38512
  · intro f hf
    obtain ⟨a, b, hab⟩ := h_step_43002 f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ aux_sym_10642, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ aux_sym_10642)]
    exact hab
  · rw [h_step_4301, map_mul, aux_sym_6200, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m aux_sym_5293
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ aux_sym_10642)]
    have h_step_54261 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have h_step_35767 : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ aux_sym_5293, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with aux_sym_7610
    have h_step_27291 : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', h_step_4301, hfg, Derivation.leibniz, h_step_35767, Derivation.leibniz, Derivation.leibniz_pow,
        aux_sym_7610]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have h_step_49153 : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [aux_sym_7610, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have h_step_13577 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have h_step_2978 := le_of_derivation_lem_37 ht hfin D hO hπ h_step_2030 h_step_54261
      have h_step_32225 := le_of_derivation_lem_37 ht hfin D hO hπ h_step_2030 h_step_11963
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, aux_sym_6200, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt h_step_2978 h_step_51978
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr h_step_49153)).trans
          h_step_32225) h_step_51978
    rw [h_step_27291, map_mul, map_zpow₀, ← hvf]
    have aux_sym_706 : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr aux_sym_706) h_step_13577

end IntermediateFieldValuationNs48

open IntermediateFieldValuationNs48 in
public theorem aux_lem_4263 : auxDef_6600 := by
  intro _ F K _ _ _ _ P t y r D k O _ h_step_1237 h_step_16576 hD hr hdisc hO h_step_38711
  exact ⟨fun h1 f hf => aux_mem_lem_1759 D h_step_1237 h_step_16576 hD hdisc hO h_step_38711 h1 hf,
    fun hlt => aux_sym_9253 D h_step_1237 hD hr hO h_step_38711 hlt⟩

end AuxNs3019.AuxNs6255
